//! Read the length-prefixed FTLC unit, including its actual source and
//! dependency list. A .o from a different input must never enter a build.
use crate::digest;
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Serialize)]
pub struct Unit {
    pub target: String,
    pub source_sha256: String,
    pub headers: BTreeMap<PathBuf, String>,
    pub definitions: Vec<String>,
    pub imports: Vec<String>,
}

fn records(mut bytes: &[u8]) -> Result<Vec<(&str, &str)>> {
    bytes = bytes
        .strip_prefix(b"FTLCUNITftlc-unit 1\n")
        .context("expected an FTLC v1 unit")?;
    let mut result = vec![];
    while !bytes.is_empty() {
        let end = bytes
            .iter()
            .position(|b| *b == b'\n')
            .context("unfinished record")?;
        let (tag, len) = std::str::from_utf8(&bytes[..end])?
            .split_once(' ')
            .context("invalid record header")?;
        let size = len.parse::<usize>()?;
        bytes = &bytes[end + 1..];
        ensure!(
            size < bytes.len() && bytes[size] == b'\n',
            "truncated {tag}"
        );
        result.push((tag, std::str::from_utf8(&bytes[..size])?));
        bytes = &bytes[size + 1..];
    }
    Ok(result)
}

pub fn read(path: &Path, object: &Path, stdin: bool) -> Result<Unit> {
    let bytes = fs::read(object)?;
    let records =
        records(&bytes).with_context(|| format!("malformed unit for {}", path.display()))?;
    let mut fields = BTreeMap::new();
    let mut headers = BTreeMap::new();
    for (tag, value) in records {
        if tag == "header" {
            let (_, name) = value.split_once(' ').context("invalid header entry")?;
            let name = Path::new(name);
            headers.insert(
                name.to_owned(),
                digest(fs::read(name).with_context(|| format!("header {}", name.display()))?),
            );
        } else {
            ensure!(fields.insert(tag, value).is_none(), "duplicate {tag}");
        }
    }
    let field = |key: &str| {
        fields
            .get(key)
            .copied()
            .with_context(|| format!("missing {key} in FTLC unit"))
    };
    let source = field("source")?;
    ensure!(
        source.as_bytes() == fs::read(path)?,
        "FTLC unit source changed"
    );
    if !stdin {
        ensure!(
            Path::new(field("path")?) == path.canonicalize()?,
            "FTLC compiled a different source"
        );
    }
    ensure!(
        field("lang")? == "c++" && field("opt")? == "3" && field("mode")?.starts_with("202311 "),
        "wrong FTLC language, standard or optimization"
    );
    Ok(Unit {
        target: field("target")?.to_owned(),
        source_sha256: digest(source),
        headers,
        definitions: field("defs")?.lines().map(str::to_owned).collect(),
        imports: field("undefs")?.lines().map(str::to_owned).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unit_records_are_framed_by_byte_count() {
        let data = b"FTLCUNITftlc-unit 1\nsource 6\nabc\n\xc2\xa3\n";
        assert_eq!(records(data).unwrap(), vec![("source", "abc\n£")]);
        for invalid in [
            &data[..data.len() - 1],
            b"FTLCUNITftlc-unit 1\nx 18446744073709551615\n",
            b"ELF",
        ] {
            assert!(records(invalid).is_err());
        }
    }
}
