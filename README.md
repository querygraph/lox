# Lux

Lux is a native Rust compiler and proof driver for a small fragment of C++23
and AnTT. The first target is PluPlu built with FTLC. Ordinary PluPlu builds
and executables have no dependency on Lux or a prover.

## Check PluPlu

Run these commands at the root of the Lux checkout. The Make targets use
a sibling PluPlu checkout at `../pluplu` by default. Set `PLUPLU` to check
another checkout, for example `make lux-check PLUPLU=../pluca`.

```sh
make lux-check
export PATH="$PWD/target/debug:$PATH"
lux model ../pluplu/src/fast_tc.cpp --only FK::under
lux build ../pluplu --out build/checked
lux verify ../pluplu build/checked
```

A directory selects the bundled [specification](pluplu/Spec.antt) and
[proofs](pluplu/Proof.antt). Lux reads the source list from PluPlu's Makefile,
compiles each unit with `-std=c++23 -O3`, and compares the linked program
with a direct FTLC build. The [16 selected definitions](src/pluplu.rs)
include the following examples.

| Selected definition | Equality checked for all input words |
| --- | --- |
| `node_tag` | Keep bits 0 through 3, clear the rest |
| `node_lbr` | Extract bits 8 through 31 |
| `node_sup` | Extract bits 9 through 31, omitting the copy flag |
| `if_flag` | Return the supplied value exactly when the mask intersects the word, otherwise return zero |
| `FK::under` | Preserve the row in the high half and the substitution in the low half |
| `pair_key` in each kernel | Pack the smaller ID high and the larger ID low |

The reference implementation is named `ref_pair_key` in AnTT. The
claims cover selected helpers. The remaining functions, concurrent access,
memory management and Lean kernel correctness are outside the claims.

## Try both directions

Save this as `pick.cpp`.

```cpp
#include <stdint.h>
uint32_t smaller(uint32_t x, uint32_t y) { return x < y ? x : y; }
```

Save the independent specification as `pick.antt`.

```antt
from lux.Word use W32, choose, lt32

abbrev pub smaller : W32 → W32 → W32
smaller x y = choose (lt32 x y) x y
```

```sh
lux check pick.cpp
lux model pick.cpp --only smaller > extracted.antt
lux build pick.antt --out build/pick
lux verify pick.antt build/pick
lux build extracted.antt --out build/round-trip
```

Swap the two results in `pick.cpp` and repeat the first command. The
elaborator refuses the equality. A refusal can also mean that an equality
needs a handwritten proof. Lux tries reflexivity by default. Pass
`--proof FILE.antt` to supply `pub proof_smaller : Goals.Goal_smaller` with
`use lux.Goals`. The generated root checks the proof against the exact
equality. Look at `src/Goals.antt` under the output directory to see the type.

For the full handwritten example and a native client, run

```sh
lux build pluplu/Spec.antt --proof pluplu/Proof.antt --out build/words
.tools/ftlc/bin/ftlc -std=c++23 -O3 -Ibuild/words tests/native.cpp \
    build/words/generated.o -o build/words-client
build/words-client
```

Use your FTLC path if you built with another installation. Keep clients
outside the saved directory when using `verify`, which checks its entire
file inventory.

## Commands and supported language

* `model` prints the extracted AnTT. With `--out DIR` it also saves the project
  for inspection. A model carries no proof or compiled unit.
* `check` requires a specification. C++ uses the same-stem `.antt` file or
  `--spec FILE`. By default, top-level `abbrev pub` declarations select the
  exports. Repeat `--only NAME` for an explicit selection. Use the qualified
  C++ name for a static method and its final component in AnTT.
* `build` requires a new `--out DIR`. The directory contains the FTLC units,
  exact AnTT project, kernel log and SHA-256 inventory. AnTT inputs also
  produce `generated.h` and `generated.cpp`. Native programs link only the FTLC
  units. `verify INPUT DIR` repeats extraction and proof with the same options
  and compares the files, compiler, theorem names and checker identities.
* `--json` gives a machine-readable report. Exit 0 means the requested action
  succeeded, 1 means AnTT refused the proof, and 2 means no result, including
  unsupported syntax, missing tools, timeouts and stale builds.

The C++ reader accepts a single return expression in a free function or an
inline static method with at least one parameter. It supports Boolean values,
unsigned 32- and 64-bit words, literal constants, typed conversions, bitwise
operations, constant in-range shifts, word comparisons, logical operations
and conditional expressions. It requires pure, supported expressions in
every branch. It declines ambiguous overloads, signed arithmetic, variable
shifts, pointers, mutation, loops and calls.

The executable AnTT subset uses single-clause `abbrev pub` definitions with
`Bit`, `W32` and `W64` interfaces, positional arguments, prefix operations from
`lux.Word`, pairs, projections and earlier definitions. Products put the low
half first. See `lux model` for executable syntax. The companion proof is
ordinary AnTT and is never compiled into the native unit.

## Rust and Rattle

```sh
make lux-test
make lux-rattle
```

The first command runs the Rust unit and live bridge tests. They compare
FTLC units byte for byte with direct builds, link and run both generated
implementations on 65,536 inputs each, and demand rejection of bad masks,
shifts, packing, holes, axioms and changed artifacts.

The second command runs independent packages through `rat --offline prove`
and writes the [probe results](target/rattle.json). It requires a prepared
`rat` installation. The tested version is rat 0.2.0 with Rattle revision
`3237c1496bb7566637d2bacf51c67d8c984d4e56`. The toolchain runs in Docker on
this Mac. The [test](tests/rattle.rs) checks the reported revision.

| Native Rust subset | Observed Rattle result |
| --- | --- |
| [Width checks and shift wiring](src/layout.rs) | Proved three total contracts. Changing the left boundary from `<` to `<=` left an unproved goal. |
| [Expressions](src/ir.rs) and [lowering](src/ops.rs) | Accepted the Rust modules |
| [AnTT generation](src/word.rs) and [C++ generation](src/reverse.rs) | Accepted both module groups |
| Ordered maps and sets | Accepted |
| Filesystem reads and monotonic clock | Refused in a confined function, accepted with explicit I/O permission |
| `std::process::Command` | Name unavailable in this toolchain |

The layout test exposes the `//%` contract lines and adds
`#![dialect(Rust)]` in a temporary package. It uses the same function bodies
as Cargo. The other module probes copy the Rust sources unchanged. Acceptance
means the Rattle proof command succeeded for that package and its generated
obligations. Only the three explicit contracts state functional properties
of Lux itself. The native host, libclang binding, process execution, proof
driver and Cargo dependencies remain outside those proofs.

## Tools and trust

Use Rust with edition 2024 support and the locked Cargo dependencies.
The tested setup uses FTLC 0.4.24 and LLVM 21. Set `FTLC`, `CLANGXX` and
`LIBCLANG_PATH` as needed. Unless you set `FTLC`, `make lux-check` and
`make lux-test` install the pinned compiler at `.tools/ftlc/bin/ftlc` on
first use. The CLI and editor build also look there.

On Linux, put `antt` and `antt-core` on PATH or set `ANTT` and `ANTT_CORE`
to absolute paths. For an existing Linux container, set `ANTT_CONTAINER` and
use paths inside it. On macOS the default is the running Vox container
`vox-antt-61008ed2` with binaries in `/home/vox/tools`. Lux does not start
a container. It sends only the proof project and uses a fresh cache.
The runner needs a POSIX shell, tar, mktemp and sha256sum.

FTLC compiles the original code. Lux compares FTLC preprocessing before and
after compilation, then reads the typed expressions with libclang. FTLC
leaves built-in headers as includes. On ARM, Lux removes the unused x86
intrinsics include from the Clang input. This adapter, agreement of the
two compilers, word semantics and native code generation are trusted.

AnTT checks equations between the extracted code and the specification.
For AnTT input, Lux re-extracts the generated C++ and checks it against the
original AnTT text. The runner requires both kernels, the selected theorems,
zero native extensions and no axioms. A successful run establishes those
model equalities. It cannot establish compiler correctness or the behavior
of unselected code.
