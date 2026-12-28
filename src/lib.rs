//! The pure Lux compiler core. Cargo and Rattle start from this same file.
//! Keep libclang, files, subprocesses and report formats in the CLI.
#![forbid(unsafe_code)]

pub mod evaluate;
pub mod flow;
pub mod ir;
pub mod layout;
pub mod ops;
pub mod reverse;
pub mod word;
