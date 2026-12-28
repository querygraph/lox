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

// FTLC 0.4.24 for x64-linux puts the v1 stream in a relocatable ELF
// object. Only the named section is evidence, never a match in other data.
fn elf_unit(bytes: &[u8]) -> Result<&[u8]> {
    const SHDR_SIZE: usize = 64;
    const SHT_PROGBITS: u32 = 1;
    const SHT_STRTAB: u32 = 3;
    const SHF_COMPRESSED: u64 = 0x800;

    fn field<const N: usize>(data: &[u8], offset: usize) -> Result<[u8; N]> {
        data.get(offset..)
            .and_then(|s| s.first_chunk())
            .copied()
            .context("truncated ELF field")
    }
    let half = |at| -> Result<u16> { Ok(u16::from_le_bytes(field(bytes, at)?)) };
    let word = |s: &[u8], at| -> Result<u32> { Ok(u32::from_le_bytes(field(s, at)?)) };
    let wide = |s: &[u8], at| -> Result<u64> { Ok(u64::from_le_bytes(field(s, at)?)) };
    let range = |offset: u64, size: u64| -> Result<&[u8]> {
        let start = usize::try_from(offset)?;
        let len = usize::try_from(size)?;
        bytes
            .get(start..)
            .and_then(|s| s.get(..len))
            .context("ELF range outside object")
    };
    ensure!(
        bytes.starts_with(b"\x7fELF\x02\x01\x01")
            && half(16)? == 1 // ET_REL
            && half(18)? == 62 // EM_X86_64
            && word(bytes, 20)? == 1
            && half(52)? == 64
            && usize::from(half(58)?) == SHDR_SIZE,
        "expected a little-endian ELF64 x86-64 relocatable object"
    );
    // FTLC uses ordinary section counts and indices, without ELF extensions.
    let shoff = wide(bytes, 40)?; // e_shoff
    let count = half(60)?;
    let names = half(62)?; // e_shstrndx
    ensure!(
        shoff >= 64 && 0 < names && names < count && count < 0xff00,
        "invalid ELF section table"
    );
    let table = range(shoff, u64::from(count) * SHDR_SIZE as u64)?;
    ensure!(
        table.starts_with(&[0; SHDR_SIZE]),
        "invalid ELF null section"
    );
    let strings = table
        .chunks_exact(SHDR_SIZE)
        .nth(usize::from(names))
        .context("missing ELF section names")?;
    let data = |s: &[u8]| {
        ensure!(wide(s, 8)? & SHF_COMPRESSED == 0, "compressed ELF section");
        range(wide(s, 24)?, wide(s, 32)?) // sh_offset, sh_size
    };
    ensure!(
        word(strings, 4)? == SHT_STRTAB,
        "invalid ELF section name table"
    );
    let strings = data(strings)?;
    ensure!(
        strings.first() == Some(&0) && strings.last() == Some(&0),
        "invalid ELF section names"
    );
    let mut unit = None;
    for section in table.chunks_exact(SHDR_SIZE).skip(1) {
        let offset = usize::try_from(word(section, 0)?)?;
        let name = strings.get(offset..).context("invalid ELF section name")?;
        if name.starts_with(b".ftlc.tu\0") {
            ensure!(unit.is_none(), "duplicate .ftlc.tu");
            ensure!(
                word(section, 4)? == SHT_PROGBITS,
                "expected .ftlc.tu PROGBITS"
            );
            unit = Some(data(section)?);
        }
    }
    unit.context("missing .ftlc.tu")
}

fn records(object: &[u8]) -> Result<Vec<(&str, &str)>> {
    let elf = object.starts_with(b"\x7fELF");
    let payload = if elf {
        elf_unit(object)?
    } else {
        object
            .strip_prefix(b"FTLCUNIT")
            .context("expected an FTLC unit")?
    };
    let mut bytes = payload
        .strip_prefix(b"ftlc-unit 1\n")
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
    if elf {
        ensure!(
            result.contains(&("target", "x64-linux")),
            "wrong FTLC target for x86-64 ELF"
        );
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

    // Put the table before the payload and include another PROGBITS section.
    // Neither the section order nor offsets need to match FTLC's writer.
    const STRINGS: usize = 128;
    const UNIT: usize = 192;
    const OTHER: usize = 256;

    fn elf(payload: &[u8]) -> Vec<u8> {
        let mut obj = vec![0; 320];
        obj[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        obj[16] = 1; // ET_REL
        obj[18] = 62; // EM_X86_64
        obj[20] = 1;
        obj[40] = 64;
        obj[52] = 64;
        obj[58] = 64;
        obj[60] = 4;
        obj[62] = 1;
        let mut section = |at: usize, name, kind, data: &[u8]| {
            let offset = obj.len() as u64;
            obj[at] = name;
            obj[at + 4] = kind;
            obj[at + 24..at + 32].copy_from_slice(&offset.to_le_bytes());
            obj[at + 32..at + 40].copy_from_slice(&(data.len() as u64).to_le_bytes());
            obj[at + 48] = 1;
            obj.extend_from_slice(data);
        };
        section(STRINGS, 10, 3, b"\0.ftlc.tu\0.shstrtab\0.ftlc.tu.extra\0");
        section(OTHER, 20, 1, b"ftlc-unit 1\ntarget 9\nx64-linux\n");
        section(UNIT, 1, 1, payload);
        obj
    }

    #[test]
    fn elf_unit_checks_the_original_input() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.cpp");
        let object = dir.path().join("test.o");
        fs::write(&path, "int x;\n").unwrap();
        let name = path.canonicalize().unwrap();
        let name = name.to_str().unwrap();
        let payload = format!(
            "ftlc-unit 1\npath {}\n{name}\ntarget 9\nx64-linux\nlang 3\nc++\nopt 1\n3\n\
             mode 11\n202311 0000\ndefs 2\nx\n\nundefs 0\n\nsource 7\nint x;\n\n",
            name.len()
        );
        fs::write(&object, elf(payload.as_bytes())).unwrap();
        let unit = read(&path, &object, false).unwrap();
        assert_eq!(unit.target, "x64-linux");
        assert_eq!(unit.source_sha256, digest("int x;\n"));
        assert_eq!(unit.definitions, ["x"]);
        assert!(unit.imports.is_empty());

        let other = dir.path().join("copy.cpp");
        fs::copy(&path, &other).unwrap();
        assert!(read(&other, &object, false).is_err());
        fs::write(&path, "int y;\n").unwrap();
        assert!(read(&path, &object, false).is_err());
        assert!(read(&path, &object, true).is_err());
    }

    #[test]
    fn elf_requires_one_well_framed_x64_section() {
        let payload = b"ftlc-unit 1\ntarget 9\nx64-linux\nsource 2\nhi\n";
        let obj = elf(payload);
        assert_eq!(
            records(&obj).unwrap(),
            [("target", "x64-linux"), ("source", "hi")]
        );
        assert!(records(payload).is_err());
        assert!(records(&elf(b"FTLCUNITftlc-unit 1\ntarget 9\nx64-linux\n")).is_err());
        assert!(records(&elf(b"ftlc-unit 1\ntarget 9\na64-linux\n")).is_err());
        for end in 0..obj.len() {
            assert!(records(&obj[..end]).is_err(), "truncated at {end}");
        }
        for (at, value) in [
            (4, 1),           // ELF32
            (5, 2),           // big endian
            (16, 2),          // executable
            (18, 183),        // AArch64
            (58, 32),         // short section header
            (62, 4),          // out-of-range e_shstrndx
            (64, 1),          // nonempty null section
            (STRINGS + 4, 1), // not a string table
            (UNIT, 255),      // out-of-range name
            (UNIT, 20),       // only .ftlc.tu.extra
            (OTHER, 1),       // duplicate .ftlc.tu
            (UNIT + 4, 8),    // SHT_NOBITS
            (UNIT + 9, 8),    // SHF_COMPRESSED
        ] {
            let mut bad = obj.clone();
            bad[at] = value;
            assert!(records(&bad).is_err(), "byte {at} = {value}");
        }
        for at in [40, STRINGS + 24, STRINGS + 32, UNIT + 24, UNIT + 32] {
            let mut bad = obj.clone();
            bad[at..at + 8].fill(0xff);
            assert!(records(&bad).is_err(), "invalid offset or size at {at}");
        }
    }
}
