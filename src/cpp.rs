//! Typed inventory of the active C++ program. Keep the FTLC text alongside
//! a preorder tree with byte ranges. This layer includes bodies for which
//! there is no executable Word lowering, including methods and lambdas.
use crate::{digest, frontend};
use anyhow::{Result, ensure};
use clang::{Entity, EntityKind as K};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(Serialize, Clone)]
pub struct Definition {
    pub file: PathBuf,
    pub line: u32,
    pub column: u32,
    pub end_line: u32,
    pub name: String,
    pub kind: String,
    pub signature: String,
    pub body_sha256: String,
    pub instances: BTreeSet<String>,
    pub nodes: usize,
    pub calls: BTreeSet<String>,
    #[serde(flatten)]
    pub analysis: crate::coverage::Analysis,
}

#[derive(Default)]
pub struct Coverage {
    pub definitions: BTreeMap<String, Definition>,
    pub kinds: BTreeMap<String, usize>,
    pub units: usize,
}

// A child count lets a consumer reconstruct every subtree without
// interpreting C++ spellings. Tokens and locations refer to the saved .ii.
#[derive(Serialize)]
struct Node(usize, u32, u32, usize);
#[derive(Serialize, Default)]
struct Tree {
    dictionary: Vec<(String, String, String)>,
    nodes: Vec<Node>,
    #[serde(skip)]
    ids: BTreeMap<(String, String, String), usize>,
}

pub fn callable(c: Entity<'_>) -> bool {
    match c.get_kind() {
        K::LambdaExpr => true,
        K::FunctionDecl
        | K::FunctionTemplate
        | K::Constructor
        | K::Destructor
        | K::ConversionFunction
        | K::Method => c.is_definition(),
        _ => false,
    }
}

pub fn name(e: Entity<'_>) -> String {
    if e.get_kind() == K::LambdaExpr {
        return "<lambda>".into();
    }
    let mut parts = vec![e.get_name().unwrap_or_default()];
    let mut parent = e.get_semantic_parent();
    while let Some(p) = parent {
        if !matches!(
            p.get_kind(),
            K::StructDecl
                | K::UnionDecl
                | K::ClassDecl
                | K::ClassTemplate
                | K::ClassTemplatePartialSpecialization
                | K::Namespace
        ) {
            break;
        }
        if let Some(s) = p.get_name().filter(|x| !x.is_empty()) {
            parts.push(s);
        }
        parent = p.get_semantic_parent();
    }
    parts.reverse();
    parts.join("::")
}

struct Visitor<'a> {
    tree: Tree,
    coverage: &'a mut Coverage,
    unit: &'a str,
    text: &'a str,
}

impl Visitor<'_> {
    fn visit(&mut self, c: Entity<'_>, calls: &mut BTreeSet<String>) -> Result<()> {
        let kind = c.get_kind();
        let children = c.get_children();
        let label = format!("{kind:?}");
        let ty = c
            .get_type()
            .map(|t| t.get_display_name())
            .unwrap_or_default();
        let key = (label.clone(), c.get_name().unwrap_or_default(), ty.clone());
        let id = *self.tree.ids.entry(key.clone()).or_insert_with(|| {
            let n = self.tree.dictionary.len();
            self.tree.dictionary.push(key);
            n
        });
        let (start, end) = c
            .get_range()
            .map(|r| {
                (
                    r.get_start().get_file_location().offset,
                    r.get_end().get_file_location().offset,
                )
            })
            .unwrap_or((0, 0));
        let begin = self.tree.nodes.len();
        self.tree.nodes.push(Node(id, start, end, children.len()));
        *self.coverage.kinds.entry(label.clone()).or_default() += 1;
        if kind == K::CallExpr {
            let target = c.get_reference().map(name).unwrap_or_default();
            calls.insert(if target.is_empty() {
                "<indirect>".into()
            } else {
                target
            });
        }
        if !callable(c) {
            for child in children {
                self.visit(child, calls)?;
            }
            return Ok(());
        }
        let mut own = BTreeSet::new();
        for child in children {
            self.visit(child, &mut own)?;
        }
        let (file, line, column) = c.get_location().unwrap().get_presumed_location();
        let end_line = c.get_range().unwrap().get_end().get_presumed_location().1;
        let name = name(c);
        let body = self
            .text
            .get(start as usize..end as usize)
            .unwrap_or_default();
        ensure!(!body.is_empty(), "no source range for {file}:{line} {name}");
        let body_sha256 = digest(body);
        // Header bodies can differ between preprocessor configurations.
        // Never merge variants solely on their spelling or line.
        let key = format!("{file}:{line}:{column}:{name}:{ty}:{body_sha256}");
        let d = self
            .coverage
            .definitions
            .entry(key)
            .or_insert_with(|| Definition {
                file: file.into(),
                line,
                column,
                end_line,
                name,
                kind: label,
                signature: ty,
                body_sha256,
                instances: BTreeSet::new(),
                nodes: self.tree.nodes.len() - begin,
                calls: BTreeSet::new(),
                analysis: crate::coverage::Analysis::new(frontend::inventory(c)),
            });
        d.instances.insert(self.unit.into());
        d.calls.extend(own);
        Ok(())
    }
}

impl Coverage {
    pub fn inspect(
        &mut self,
        root: Entity<'_>,
        text: &str,
        path: &Path,
        out: Option<&Path>,
    ) -> Result<()> {
        let file = path.file_name().unwrap().to_str().unwrap();
        let mut visitor = Visitor {
            coverage: self,
            tree: Tree::default(),
            text,
            unit: file,
        };
        for c in root
            .get_children()
            .into_iter()
            .filter(|e| e.is_in_main_file())
        {
            visitor.visit(c, &mut BTreeSet::new())?;
        }
        ensure!(!visitor.tree.nodes.is_empty(), "no typed nodes for {file}");
        if let Some(out) = out {
            fs::write(out.join(format!("{file}.ii")), text)?;
            serde_json::to_writer(
                std::io::BufWriter::new(fs::File::create(out.join(format!("{file}.ast.json")))?),
                &visitor.tree,
            )?;
        }
        self.units += 1;
        Ok(())
    }

    pub fn save(&self, dir: &Path) -> Result<serde_json::Value> {
        let defs = self.definitions.values().collect::<Vec<_>>();
        let groups = defs
            .iter()
            .fold(BTreeMap::<&str, usize>::new(), |mut m, d| {
                *m.entry(&d.kind).or_default() += 1;
                m
            });
        let info = serde_json::json!({
            "units":self.units,"typed_nodes":self.kinds.values().sum::<usize>(),
            "definitions":defs.len(),"definition_kinds":groups,"node_kinds":self.kinds,
            "word_candidates":defs.iter().filter(|f|f.analysis.word_error.is_none()).count(),
        });
        fs::write(
            dir.join("definitions.json"),
            serde_json::to_vec_pretty(&defs)?,
        )?;
        Ok(info)
    }
}
