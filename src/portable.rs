//! Run the same immutable AnTT image as the portable Vox checker.
//! Only the generated proof project is sent on stdin.
use crate::digest;
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{env, fs, path::Path, process::Command};

pub const ARCHIVE: &str = "9eed10cb494f9a5b7b0c7551765ea4f341ee1efc4f582ee9faee5582cc852dc3";
pub const TOOLS: [&str; 2] = [
    "61008ed2c260628a2a73fdce1643d9cdcaeb02d94f9e0acd66c128da80c577f8",
    "388fc89b22a125f72d275cb5bb737d1a2d8ff206ea02c2fe69ac8119aa8a3be7",
];
const LAYER: &str = "sha256:3dd03629a8f8903a0cfb1ab12579dc3ad9ed61d02e6adc1a16690d1c9fa6e80f";
const TAG: &str = "vox-antt:3dd03629a8f8903a0cfb";

fn local() -> Result<String> {
    let host = if let Ok(host) = env::var("DOCKER_HOST") {
        host
    } else {
        String::from_utf8(crate::frontend::output(Command::new("docker").args([
            "context",
            "inspect",
            "--format",
            "{{.Endpoints.docker.Host}}",
        ]))?)?
        .trim()
        .to_string()
    };
    ensure!(
        host.starts_with("unix:///"),
        "select a local Docker socket for the bundled checker"
    );
    Ok(host)
}

fn docker(host: &str) -> Command {
    let mut cmd = Command::new("docker");
    cmd.env_remove("DOCKER_CONTEXT").args(["--host", host]);
    cmd
}

pub fn launch(archive: Option<&Path>) -> Result<Command> {
    let host = local()?;
    let inspect = || docker(&host).args(["image", "inspect", TAG]).output();
    let mut state = inspect()?;
    if !state.status.success() {
        let archive = archive.context(
            "portable AnTT image unavailable. Set LOX_ANTT_IMAGE to vox-antt-linux-amd64.tar.gz",
        )?;
        let bytes = fs::read(archive).context("opening the portable AnTT image")?;
        ensure!(digest(bytes) == ARCHIVE, "unexpected AnTT archive hash");
        crate::frontend::output(
            docker(&host)
                .args(["image", "load", "--quiet", "--input"])
                .arg(archive),
        )?;
        state = inspect()?;
    }
    ensure!(
        state.status.success(),
        "Docker image unavailable: {}",
        String::from_utf8_lossy(&state.stderr)
    );
    let info: Value = serde_json::from_slice(&state.stdout)?;
    let img = &info[0];
    let id = img["Id"].as_str().context("missing Docker image ID")?;
    let cfg = &img["Config"];
    let empty = |v: &Value| {
        v.is_null()
            || v.as_array().is_some_and(|a| a.is_empty())
            || v.as_object().is_some_and(|o| o.is_empty())
    };
    ensure!(
        id.starts_with("sha256:")
            && id.len() == 71
            && id[7..].bytes().all(|c| c.is_ascii_hexdigit())
            && img["Os"] == "linux"
            && img["Architecture"] == "amd64"
            && img["RootFS"]["Layers"] == serde_json::json!([LAYER])
            && cfg["Env"] == serde_json::json!(["PATH=/antt/bin:/bin", "HOME=/tmp"])
            && empty(&cfg["Entrypoint"])
            && empty(&cfg["Volumes"]),
        "unexpected configuration for the portable AnTT image"
    );
    let mut cmd = docker(&host);
    cmd.args([
        "run",
        "--rm",
        "-i",
        "--platform",
        "linux/amd64",
        "--pull=never",
        "--user",
        "10001:10001",
        "--init",
        "--network",
        "none",
        "--read-only",
        "--security-opt",
        "no-new-privileges",
        "--cap-drop",
        "ALL",
        "--tmpfs",
        "/tmp:rw,nosuid,nodev,mode=1777",
        "--workdir",
        "/tmp",
        id,
        "sh",
    ]);
    Ok(cmd)
}
