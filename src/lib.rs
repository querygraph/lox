//! The pure Lox compiler core. Cargo and Rattle start from this same file.
//! Keep libclang, files, subprocesses and report formats in the CLI.
#![forbid(unsafe_code)]

pub mod definedness;
pub mod evaluate;
pub mod integer;
pub mod ir;
pub mod lifetime;
pub mod ops;
pub mod order;
pub mod reverse;
pub mod synchronization;
pub mod word;

pub use rats_flow as flow;
pub use rats_layout as layout;
pub use rats_script as script;
