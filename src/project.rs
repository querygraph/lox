//! The PluPlu build is discovered from its actual SRC assignment. Refuse
//! drift between the make target and the sources we would otherwise miss.
use crate::{digest, frontend};
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(PartialEq, Eq)]
pub struct Project {
    pub units: Vec<PathBuf>,
    pub inputs: BTreeMap<PathBuf, String>,
}

/// The value of a variable with one plain definition. Appending to it, a
/// default or a value for one target would escape us otherwise.
fn variable<'a>(make: &'a str, key: &str) -> Result<&'a str> {
    let mut defs = make
        .lines()
        .filter(|s| !s.starts_with('\t'))
        .filter_map(|s| s.split_once('='))
        .filter(|(left, _)| {
            let name = left.trim_end().trim_end_matches([':', '?', '+', '!']);
            name.split_whitespace().last() == Some(key)
        });
    let found = defs.next().filter(|_| defs.next().is_none());
    found
        .filter(|(left, _)| left.trim_end().trim_end_matches(':').trim() == key)
        .map(|(_, value)| value.split('#').next().unwrap().trim())
        .with_context(|| format!("expected one literal {key} definition"))
}

/// Lox compiles each unit itself. Refuse a command with any other flag.
fn command(make: &str) -> Result<()> {
    ensure!(
        !make.lines().any(|s| {
            let word = s.split_whitespace().next();
            matches!(word, Some("include" | "-include" | "sinclude" | "define"))
        }),
        "unsupported Make directive"
    );
    let rules = make
        .lines()
        .enumerate()
        .filter(|(_, s)| s.starts_with("pluplu:") || s.starts_with("pluplu "))
        .map(|(i, _)| i + 1)
        .collect::<Vec<_>>();
    let [start] = rules[..] else {
        bail!("expected one rule for pluplu")
    };
    let recipe = make
        .lines()
        .skip(start)
        .take_while(|s| s.starts_with('\t'))
        .map(str::trim)
        .collect::<Vec<_>>();
    ensure!(
        recipe == ["$(FTLC) $(CXXSTD) -O3 $(SRC) -o $@"],
        "unsupported compiler command for pluplu: {recipe:?}"
    );
    Ok(())
}

pub fn read(root: &Path) -> Result<Project> {
    let make = fs::read_to_string(root.join("Makefile")).context("expected a PluPlu Makefile")?;
    let expanded = make.replace("\\\n", " ");
    let var = |key| variable(&expanded, key);
    ensure!(
        var("CXXSTD")? == frontend::FLAGS[0],
        "unsupported PluPlu language mode"
    );
    command(&expanded)?;
    let mut files = BTreeSet::new();
    let mut inputs = BTreeMap::from([(PathBuf::from("Makefile"), digest(&make))]);
    for entry in fs::read_dir(root.join("src"))? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_name().to_string_lossy().starts_with('.') {
            continue;
        }
        ensure!(
            entry.file_type()?.is_file(),
            "unexpected src entry {}",
            path.display()
        );
        if matches!(
            path.extension().and_then(|s| s.to_str()),
            Some("cpp" | "cxx" | "cc" | "C" | "c")
        ) {
            files.insert(path.clone());
        }
        inputs.insert(
            path.strip_prefix(root)?.to_owned(),
            digest(fs::read(&path)?),
        );
    }
    // The only computed list is the one PluPlu uses. Make sorts by byte order.
    let src = var("SRC")?;
    let units = if src == "$(sort $(wildcard src/*.cpp))" {
        files
            .iter()
            .filter(|p| p.extension().is_some_and(|s| s == "cpp"))
            .cloned()
            .collect::<Vec<_>>()
    } else {
        ensure!(
            !src.contains('$'),
            "unsupported Make expression in SRC: {src}"
        );
        src.split_whitespace().map(|s| root.join(s)).collect()
    };
    let declared = units.iter().cloned().collect::<BTreeSet<_>>();
    ensure!(
        !files.is_empty() && files.len() == units.len() && declared == files,
        "incomplete PluPlu build, SRC and src/ must match exactly once. Differences: {:?}",
        files.symmetric_difference(&declared).collect::<Vec<_>>()
    );
    ensure!(
        units
            .iter()
            .map(|p| p.file_stem())
            .collect::<BTreeSet<_>>()
            .len()
            == units.len(),
        "ambiguous object names"
    );
    Ok(Project { units, inputs })
}

impl Project {
    pub fn link(&self, ftlc: &Path, dir: &Path) -> Result<()> {
        let mut cmd = Command::new(ftlc);
        cmd.args(frontend::FLAGS);
        for path in &self.units {
            cmd.arg(dir.join(path.file_name().unwrap()).with_extension("o"));
        }
        let exe = dir.join("pluplu");
        frontend::output(cmd.arg("-o").arg(&exe))?;
        ensure!(
            fs::metadata(&exe)?.len() > 0,
            "FTLC yielded an empty program"
        );
        // Compare the actual native image to the ordinary all-source build.
        // Matching filenames matter on targets that embed an executable name.
        let direct = tempfile::tempdir()?;
        let other = direct.path().join("pluplu");
        frontend::output(
            Command::new(ftlc)
                .args(frontend::FLAGS)
                .args(&self.units)
                .arg("-o")
                .arg(&other),
        )?;
        ensure!(
            fs::read(&exe)? == fs::read(other)?,
            "FTLC linked image differs from the all-source build"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULE: &str = "\npluplu: $(SRC)\n\t$(FTLC) $(CXXSTD) -O3 $(SRC) -o $@\n";

    #[test]
    fn source_drift_is_not_silent() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        let make = |text: &str| fs::write(d.join("Makefile"), format!("{text}{RULE}")).unwrap();
        fs::create_dir(d.join("src")).unwrap();
        make("SRC = src/x.cpp \\\n src/y.cpp\nCXXSTD = -std=c++23");
        fs::write(d.join("src/x.cpp"), "").unwrap();
        assert!(read(d).is_err());
        fs::write(d.join("src/y.cpp"), "").unwrap();
        assert_eq!(read(d).unwrap().units.len(), 2);
        fs::write(d.join("src/forgotten.cc"), "").unwrap();
        assert!(read(d).is_err());
        // A wildcard expands in the order Make uses and hides nothing.
        let computed = "SRC = $(sort $(wildcard src/*.cpp))\nCXXSTD = -std=c++23";
        make(computed);
        assert!(read(d).is_err());
        fs::remove_file(d.join("src/forgotten.cc")).unwrap();
        assert_eq!(
            read(d).unwrap().units,
            [d.join("src/x.cpp"), d.join("src/y.cpp")]
        );
        make(&computed.replace("sort", "shuffle"));
        assert!(read(d).is_err());
    }

    #[test]
    fn an_unknown_flag_is_not_silent() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        fs::create_dir(d.join("src")).unwrap();
        fs::write(d.join("src/x.cpp"), "").unwrap();
        let plain = format!("SRC = src/x.cpp\nCXXSTD = -std=c++23\n{RULE}");
        let accepts = |text: &str| {
            fs::write(d.join("Makefile"), text).unwrap();
            read(d).is_ok()
        };
        assert!(accepts(&plain));
        assert!(!accepts(&plain.replace("-O3", "-O3 -DDEBUG")));
        assert!(!accepts(&plain.replace("-O3", "-funsigned-char")));
        assert!(!accepts(&plain.replace("c++23", "c++20")));
        for line in [
            "CXXSTD += -DDEBUG",
            "override CXXSTD = -std=c++23 -DDEBUG",
            "pluplu: CXXSTD = -std=c++23 -DDEBUG",
            "SRC += src/y.cpp",
            "include flags.mk",
        ] {
            assert!(!accepts(&format!("{plain}{line}\n")), "{line}");
        }
    }
}
