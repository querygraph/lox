//! The PluPlu build is discovered from its actual SRC assignment. Refuse
//! drift between the make target and the sources we would otherwise miss.
use crate::{digest, frontend};
use anyhow::{Context, Result, ensure};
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

pub fn read(root: &Path) -> Result<Project> {
    let make = fs::read_to_string(root.join("Makefile")).context("expected a PluPlu Makefile")?;
    let expanded = make.replace("\\\n", " ");
    let var = |key: &str| -> Result<&str> {
        let defs = expanded
            .lines()
            .filter_map(|s| s.split_once('='))
            .filter(|(k, _)| k.trim().trim_end_matches(':').trim() == key)
            .map(|(_, v)| v.split('#').next().unwrap().trim())
            .collect::<Vec<_>>();
        ensure!(defs.len() == 1, "expected one literal {key} definition");
        Ok(defs[0])
    };
    ensure!(
        var("CXXSTD")? == frontend::FLAGS[0],
        "unsupported PluPlu language mode"
    );
    let units = var("SRC")?
        .split_whitespace()
        .map(|s| root.join(s))
        .collect::<Vec<_>>();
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
    #[test]
    fn source_drift_is_not_silent() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        fs::create_dir(d.join("src")).unwrap();
        fs::write(
            d.join("Makefile"),
            "SRC = src/x.cpp \\\n src/y.cpp\nCXXSTD = -std=c++23",
        )
        .unwrap();
        fs::write(d.join("src/x.cpp"), "").unwrap();
        assert!(read(d).is_err());
        fs::write(d.join("src/y.cpp"), "").unwrap();
        assert_eq!(read(d).unwrap().units.len(), 2);
        fs::write(d.join("src/forgotten.cc"), "").unwrap();
        assert!(read(d).is_err());
    }
}
