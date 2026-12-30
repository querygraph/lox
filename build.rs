//! Tell the program which commit it was built from. Without Git, outside of
//! its own repository or with other sources than those of the commit there
//! is none.
use std::{env, path::Path, process::Command};

/// Everything that the program is made of.
const INPUTS: [&str; 6] = [
    "src",
    "pluplu",
    "proofs",
    "build.rs",
    "Cargo.toml",
    "Cargo.lock",
];

fn git(root: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .current_dir(root)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        // Do not write to the repository.
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(args)
        .output()
        .ok()?;
    let text = String::from_utf8(out.stdout).ok()?;
    out.status.success().then(|| text.trim().to_owned())
}

fn commit(root: &Path) -> Option<String> {
    let top = git(root, &["rev-parse", "--show-toplevel"])?;
    if Path::new(&top).canonicalize().ok()? != root.canonicalize().ok()? {
        return None;
    }
    for file in ["HEAD", "index", "logs/HEAD"] {
        let path = root.join(git(root, &["rev-parse", "--git-path", file])?);
        if path.exists() {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
    let mut status = vec!["status", "--porcelain", "--untracked-files=all", "--"];
    status.extend(INPUTS);
    if !git(root, &status)?.is_empty() {
        return None;
    }
    let commit = git(root, &["rev-parse", "HEAD"])?;
    (commit.len() == 40 && commit.bytes().all(|c| c.is_ascii_hexdigit())).then_some(commit)
}

fn main() {
    let root = env::var_os("CARGO_MANIFEST_DIR").expect("Cargo sets it");
    for path in INPUTS {
        println!("cargo:rerun-if-changed={path}");
    }
    if let Some(commit) = commit(Path::new(&root)) {
        println!("cargo:rustc-env=LOX_COMMIT={commit}");
    }
}
