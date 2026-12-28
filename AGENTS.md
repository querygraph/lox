# Lox contributor instructions

## Rats scripts only

No Python. Write scripts, including one-off helpers, build automation and
test drivers, in Rats, the Rust subset that Rattle can verify with AnTT.
This applies to inline scripts and generated scripts too.

Keep reusable scripts in `~/src/rats/scripts/`. Use the Den's `rats` dialect
and pin the version when consuming a shared script. See
[`proof_set.rs`](https://github.com/querygraph/rats/blob/main/scripts/proof_set.rs)
for a single-file example. A script does not need its own Cargo crate.

Keep I/O separate from the logic under proof. Run the relevant Rattle checks
and report which properties were proved and which operations remain trusted.
