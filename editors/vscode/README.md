# Lox for C++

Use **Lox: Check Setup** in a trusted folder. The local VSIX contains
the native Rust checker, FTLC 0.4.24 and the portable two-kernel AnTT
image. Install clang++ with libclang and start a local Docker engine.
The setup proof runs entirely on a built-in example.

1. Run **Lox: Open an Example**. Select **Verify limit** above the function.
2. Change the returned 100 to 99. Verify without saving. The counterexample
   at 101 appears in Problems. Restore the function and verify again.
3. In the Lox view, inspect the rule and the generated AnTT. Approving a rule
   stores a digest in your editor. A changed approval is separate from a
   changed proof. Export approvals for the native checker's `--approved` option.
4. Choose **Verify Every Function in This File** to see each verdict,
   including missing contracts and unsupported bodies. **Run TypeSec Demo**
   checks a small C++ disclosure rule and a deliberately changed copy.

Use `//@ returns expression` or `//@ ensures result == expression` immediately
above a function. Optional `//@ requires condition` clauses constrain the
inputs. Put an executable AnTT specification in a sibling `.antt` file
instead of inline rules when appropriate. Lox snapshots unsaved buffers,
their local includes and companion files in private extension storage.
It does not run the user's program to search for a counterexample.

**Verify the PluPlu Project** compiles all saved production units, compares
the native build and replays the named equalities. **Run the PluPlu Test
Suite** also executes the saved project against its local fixtures.
Only use that command on a project you trust. A project inventory, a test
result and an AnTT result have different scopes. Inspect Coverage for details.

Report review accepts portable `verdicts-1` data. Use the Den, replay and
Rattle commands with a matching Rat CLI. Review of archived data is not
a new proof. A saved package result applies only to that package.
