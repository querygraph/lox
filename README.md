# Lox

See [UniRox](UNIROX.md) for the shared verification platform and how to contribute.

Lox is a native Rust compiler and proof driver for a small fragment of C++23
and AnTT. The first target is PluPlu built with FTLC. Ordinary PluPlu builds
and executables have no dependency on Lox or a prover.

Lox, including its native CLI, is licensed under the [Apache License 2.0](LICENSE).
See [NOTICE](NOTICE) for attribution and [editors/NOTICE](editors/NOTICE)
for the separate terms of bundled tools.

## Check PluPlu

Run these commands at the root of the Lox checkout. The Make targets use
a sibling PluPlu checkout at `../pluplu` by default. Set `PLUPLU` to check
another checkout, for example `make lox-check PLUPLU=../pluca`.

```sh
make lox-check
export PATH="$PWD/target/debug:$PATH"
lox model ../pluplu/src/fast_tc.cpp --only FK::under
lox build ../pluplu --out build/checked
lox verify ../pluplu build/checked
```

A directory selects the bundled [specification](pluplu/Spec.antt) and
[proofs](pluplu/Proof.antt). Lox reads the source list from PluPlu's Makefile,
compiles each unit with `-std=c++23 -O3`, and compares the linked program
with a direct FTLC build. The [43 selected definitions](src/pluplu.rs)
include the following examples.

| Selected definition | Equality checked for all input words |
| --- | --- |
| `node_tag` | Keep bits 0 through 3, clear the rest |
| `node_lbr` | Extract bits 8 through 31 |
| `node_sup` | Extract bits 9 through 31, omitting the copy flag |
| `if_flag` | Return the supplied value exactly when the mask intersects the word, otherwise return zero |
| `FK::under` | Put the low half of a 64-bit row in the high half and the substitution in the low half |
| `pair_key` in each kernel | Pack the smaller ID high and the larger ID low |
| `Tier::used` | Subtract the first offset from the next offset modulo 2³² |
| `FK::steps_in_all` | Take the smaller of the two step budgets |
| `Vec::size`, `Vec::empty` | Read the length and test whether it is zero |
| `Prelude::list_op` | Match a registered list operation and exclude the sentinel |
| `run_of` | Pack both endpoints of a run into one word |
| `name_kind`, `name_len` | Split the top two bits from the length |
| `row_number`, `wide_place` | Divide an offset by three and place its group and lane |
| `Prelude::list_arity` | Classify operations by their number of arguments |
| `newest` | Select the later ID in signed order |
| `eight_digits` | Evaluate the packed-byte formula. The native test compares valid digits with decimal arithmetic |
| `Reader::most_lets`, `Reader::most_crefs` | Compute file-size budgets with integer division |
| `mix64`, `hash2`, `hash3`, `hstep`, `hfin` | Match the word recurrences used for table lookups |
| `FK::is_open` | Test the high bit of a 27-bit value ID |
| `ProbeBudget::next` | Select a full or short allowance from the work already charged |
| `make_link`, `in_reach`, `linked_row`, `same_mark` | Encode a relative row and six-bit mark, check the displacement and recover the row |
| `RStore::node_hash` | Choose the lookup key for applications and other terms, respecting the binder-name policy |

The [live tests](tests/bridge.rs) include PluPlu's actual `store.h` in a
small client and prove two composition laws in addition to the 43
individual claims. Every 32-bit offset satisfies
`row_at(row_number(x)) + x % 3 == x`. In the other direction
`row_number(row_at(i)) == i` holds for every `i <= 1431655765`.
Extending the domain by just one index produces a checked counterexample.
At `1431655766`, the unsigned product wraps to 2 and the result is 0.

The [link tests](tests/cpp/links.cpp) include the live reader. For a relative
displacement in the signed range (−2²⁵, 2²⁵), decoding the link recovers
the row when the mark fits in six bits. The low six bits preserve the
mark. Admitting mark 64 instead gives a checked failure with both input
rows zero and decoded row one.

The [maximum tests](tests/cpp/maximum.cpp) include PluPlu's `order.cpp`.
They check `max_of` on empty and singleton lists, on every pair and triple
of 32-bit words, and on a seven-element pattern with a repeated input.
Replacing the third input by the first produces a witness in which the
omitted input is strictly larger than either of the others.

The reference implementation is named `ref_pair_key` in AnTT. The
claims cover selected helpers. The remaining functions, concurrent access,
memory management and Lean kernel correctness are outside the claims.

## Supply a C++ model to Rat

Run `lox claims REQUEST.json --out NEW` from the project snapshot. A
request for one definition looks like this.

```json
{
  "format": "engine-request-1", "engine": "lox", "operation": "model",
  "root": ".", "target": "aarch64-macos",
  "units": [{"name":"under", "source":"bridge/under.cpp", "symbol":"FK::under"}],
  "claims": [], "supplied": []
}
```

The requested target must match the actual FTLC unit. The runner prints an
`engine-run-1` summary. Rat reads `NEW/result.json` for the measured inputs
and forwards `report.json`, `src/Code.antt` and `src/Word.antt` to the
consumer. The model itself asserts no equality. Box can check that claim
using both kernels. For a manual extraction use
`lox model bridge/under.cpp --project-root . --only FK::under --out NEW`.

These snapshot modes take literal quoted includes inside the project. They
track the including directory and then the root, including absent files
that could later shadow a header. They reject symbolic links and untracked
inputs. Rat supplies a stable snapshot and controls cache reuse.

## Try both directions

Save this as `pick.cpp`.

```cpp
#include <stdint.h>
uint32_t smaller(uint32_t x, uint32_t y) { return x < y ? x : y; }
```

Save the independent specification as `pick.antt`.

```antt
from lox.Word use W32, choose, lt32

abbrev pub smaller : W32 → W32 → W32
smaller x y = choose (lt32 x y) x y
```

```sh
lox check pick.cpp
lox model pick.cpp --only smaller > extracted.antt
lox build pick.antt --out build/pick
lox verify pick.antt build/pick
lox build extracted.antt --out build/round-trip
```

Swap the two results in `pick.cpp` and repeat the first command. The
elaborator refuses the equality. A refusal can also mean that an equality
needs a handwritten proof. Lox tries reflexivity by default. Pass
`--proof FILE.antt` to supply `pub proof_smaller : Goals.Goal_smaller` with
`use lox.Goals`. The generated root checks the proof against the exact
equality. Look at `src/Goals.antt` under the output directory to see the type.

For the full handwritten example and a native client, run

```sh
lox build pluplu/Spec.antt --proof pluplu/Proof.antt --out build/words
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
* `assess` checks inline contracts and companion specifications, with a
  separate verdict for each selected definition. `--out DIR` saves the FTLC
  unit, report, and a separate AnTT project for each claim. `verify FILE DIR`
  accepts these directories too. Repeat the original selection, companion
  and approval flags. Every selected function must have a proof or a
  kernel-checked failure witness for replay to succeed.
* `--json` gives a machine-readable report. Exit 0 means success. Exit 1
  covers a refused proof, a refutation, an open rule or a failed review.
  An exactly reproduced refutation keeps its original exit code 1 and has
  a `verified` field. Exit 2 covers unsupported code, incomplete results,
  missing tools, timeouts, stale evidence and a crash of libclang, whose
  parser follows nested code without a limit. The report is written last,
  and only to a new directory, so an older one never answers for it.

The C++ reader accepts free functions, static methods and nonvirtual
instance methods. A method can read scalar fields of a live, initialized
receiver and call other read-only methods on that receiver. In the model
ordinary arguments come first. Read fields follow in lexical path order.
`units[].bindings` records the names and bit widths. For example,
`Tier::used` takes `this->first` and `this->n` in that order. In a
read-only rule, the `this->` prefix is optional. Bit-fields, mutable
members, unions and volatile reads are rejected. The model assumes the
receiver is valid throughout the call.

Const references bind initialized, stable values. A scalar, a field of a
record and each element of a fixed array have distinct names in the model.
For [local references](tests/cpp/references.cpp), a direct binding observes
later writes through the original name. An integral conversion or a scalar
arithmetic result can create a [temporary](https://eel.is/c++draft/dcl.init.ref)
whose [lifetime](https://eel.is/c++draft/class.temporary) lasts until the
reference leaves scope. Lox checks [indirection](https://eel.is/c++draft/expr.unary.op)
even when an expression immediately takes the address of the result.
A report names a parameter without a name by its position, counted from 1:
"parameter 1 denotes a live, initialized object with stable contents".
`lox claims` in the commit `17b8c8d` left the name out.
Static and thread-local storage inside functions and local declaration
attributes are outside the fragment.
Local aggregates and field-wise constructors must initialize all members.
Each constructor reads the new object's already initialized fields in
[declaration order](https://eel.is/c++draft/class.base.init). A read of
a later field stops translation.
For a dynamic subscript, use an inline contract and `lox assess`.

```cpp
//@ requires i < 4u
//@ returns row[i]
unsigned at(const unsigned (&row)[4], unsigned i) { return row[i]; }
```

Lox translates each access into a selection and a separate bounds check on
the path that reaches it. AnTT checks definedness and the result under the
precondition. Unconditional `lox model` rejects pending safety obligations.
The decision procedure generates proof terms for the same two kernels.
For a failing obligation, Lox evaluates the input on the word expressions
and asks both AnTT kernels to reduce that same obligation at those inputs to
false. The report records this under `witness_evidence`, separately from
`evidence` for a successful universal proof. If replay fails the result is
inconclusive.

### Declarations and names from headers

Lox translates a body one expression at a time. A property of a
declaration that it never asks about would vanish from the model. So it
refuses every attribute, storage class, calling convention and pragma that
it does not know, also on the functions and constants that a body uses.
Assembly at file scope, and a directive or label in an assembly statement,
can redefine any symbol, so one of these anywhere in the unit stops the
translation. The [admission tests](tests/admission.rs) have a refused
source for each kind.

FTLC leaves system headers in its output as includes, and libclang reads
the headers of the host for them. A name can mean something else there. For
example, `MAP_ANON` is 4096 on macOS and 32 for FTLC. Lox accepts the
fixed-width integers and their `_MAX` limits, `size_t`, `ptrdiff_t`,
`intptr_t`, `uintptr_t` and `SIZE_MAX`, and both compilers confirm their
exact types and values before each run. That includes `uint64_t`, which is
`unsigned long` for FTLC and `unsigned long long` in Apple's headers. Any
other type, macro or constant from a system header stops the translation, also
when it only decides which template or specialization is chosen.

FTLC's headers also declare functions that libclang does not see, such as
further overloads of `abs`. So FTLC names the function behind every
call in a model. Lox marks each function of the program as deprecated in a copy
of the unit, and FTLC's warnings say which one it chose. The mark has no
influence on the choice. Lox refuses a function if FTLC does not confirm one of
its calls, if FTLC reports a call that libclang does not have, and if a
function with C linkage has the name of a library function. This relies on
FTLC's warnings being right.

FTLC's vector macros can expand to functions internal to it, such as
`__builtin_ftl_vop`. Lox gives them no meaning and refuses each function that
uses one.

### Receiver postconditions

A method can update its own scalar fields and call a supported `const`
getter. Use `this->field` explicitly. In a precondition this means the
entry value. In an `ensures` clause it means the final value. Use
`old(this->field)` there to refer to the entry value.

```cpp
struct Counter {
    unsigned n;
    //@ ensures this->n == old(this->n) + 1u
    //@ ensures result == this->n
    unsigned tick() { ++n; return n; }
};
```

The [counter examples](tests/cpp/state.cpp) include early returns, a
parameter that shadows a field, and `void` methods. Each path keeps the
entry value of fields it leaves untouched. The report lists written
fields under `rule.contract.writes`. A failed postcondition includes the
final field values in `example.after`. The generated AnTT theorem checks
the rule applied to those projections and, if present, the return value.

The caller provides exclusive access to a live initialized receiver.
Non-const methods take scalar parameters by value. Fields used in a
contract must occur in the body. Nested calls that mutate the receiver
are unsupported. `lox model` refuses receiver writes. Use `lox assess`
with an inline postcondition or a safety-only claim.

The bridge tests insert contract comments into scratch copies of PluPlu's
headers and prove `Vec::clear`, `ProbeBudget::begin`, `ProbeBudget::ended`
and `ProbeBudget::ran_out`. Changing the last method's doubling condition
from `< MOST` to `<= MOST` refutes the rule at exactly 2²⁴. The
[native client](tests/cpp/probe.cpp) exercises the same four methods.

### Safety claims

`lox assess file.cpp --only f --safety-only` checks evaluated operations,
lifetime and loop obligations under the stated preconditions. It ignores
result clauses and companion specifications for that run. Use
`//@ safe` to request the same check directly in the source, including
for a function with a `void` return type.

```cpp
//@ requires k < 32u
//@ safe
void update(unsigned k) {
    if (k == 0u) return;
    unsigned v = 1u << k;
}
```

The native report names the scope `safety` and records the safety theorem
separately. A proof here says nothing about the value returned. In
particular, an unsigned increment can be safe and fail a claim that it
returns its argument unchanged. Widening this example's guard to
`k <= 32u` exposes the invalid shift at 32. Use the original flags
when replaying a safety-only run. A zero-argument function has a closed
theorem, and its witnesses have an empty input list.

### Local state and loops

Bodies may update automatic scalar values, fields of initialized local
records and elements of local arrays. They can branch, return early and
call supported, nonrecursive functions in the same translation unit. For `for`, `while` and `do`, Lox follows `break` and `continue` and
proves the exit condition at the unrolling limit. An unproved bound leaves
the rule open. To cover the full input range, supply a loop invariant and an
unsigned measure on a function containing one scalar `for` or `while` loop.

```cpp
//@ invariant i <= n && count == i
//@ decreases n - i
//@ returns n
unsigned tally(unsigned n) {
    unsigned count = 0u;
    for (unsigned i = 0u; i < n; ++i) { ++count; }
    return count;
}
```

The frontend applies the induction rule. AnTT checks the initial invariant,
its preservation, a strict decrease on every back edge and the result on
every invariant exit. The fresh loop state ranges over all words. A failing
obligation here can describe an unreachable state, so it is reported as
an open proof with a state witness. This mode requires scalar declarations
before the loop, a single back edge and a final return expression.

Scalar values are Booleans and signed or unsigned 8-, 16-, 32- and 64-bit
integers, and [enumerations](tests/cpp/enumerations.cpp) with a fixed
underlying type. A contract sees the integer behind an enumerator. Lox
reads the promotions and conversions from Clang. The word library models
narrowing, sign extension, comparisons, bitwise operations, variable
shifts, addition, subtraction, multiplication, quotient and remainder.
For C++23 the count of a [shift](https://eel.is/c++draft/expr.shift) must be
in range. A signed right shift rounds down. Signed arithmetic must fit and
[division and remainder](https://eel.is/c++draft/expr.mul) require a nonzero
divisor and a representable quotient. For example, an unguarded signed
increment fails at the maximum input. Unsigned addition wraps.
The [signed predicates](src/definedness.rs) test operand and result signs,
a zero divisor and the exceptional quotient. Rattle checks the Boolean
laws. A separate [exhaustive test](tests/integer.rs) compares all 65,536
signed byte pairs against Rust's checked arithmetic.

Lox declines ambiguous overloads, writes through reference parameters, indirect
calls and recursion. A proof can stay open when the decision diagram
exceeds its budget. The decision procedure handles multiplication via
shifted partial products and division via a restoring divider. It shares
subexpressions in the AnTT proof and uses a finite search budget.
When a precondition fixes particular input bits, Lox can derive those
bits from the guard's decision diagram before reducing the body. The
[AnTT lemmas](src/Decision.antt) check each forced bit and keep the
simplification inside the guarded theorem. Counterexamples retain the
required input bits.
A successful sample run never closes a claim.

### Switches and compiler functions

A [switch](tests/cpp/switches.cpp) enters at a label and runs on through
later ones until a `break`. Its labels must be direct parts of the body.
Ranges of cases and declarations in the header are unsupported. If control
runs off the end of a function with a result, or reaches
`__builtin_unreachable()` or `std::unreachable()`, the behavior is
undefined. Lox asks for a proof that this cannot happen.

Of the [compiler functions](tests/cpp/builtins.cpp) Lox knows
`__builtin_expect`, `__builtin_popcount`, `__builtin_ctz` and
`__builtin_clz` with their `l` and `ll` forms, `__builtin_bswap32` and
`__builtin_bswap64`. Counting the zeros of a zero is undefined.

### Functions modeled for some inputs

Some inputs may lead to code that Lox cannot read, such as a volatile
variable or an external call. Lox then models the function for the other
inputs and asks for a proof that control does not reach that code.

```cpp
unsigned observed(unsigned x) { volatile unsigned y = x; return y; }

//@ requires x < 8u
//@ returns 2u * x
unsigned doubled(unsigned x) {
    if (x >= 8u) return observed(x);
    return x * 2u;
}
```

Without the precondition the claim stays open. The report names the reason
and gives such an input under `bound_example`. It is no counterexample,
since the model does not say what the function does with it. `model`,
`build` and `claims` refuse such a function, because whoever takes a model
applies it to every input. Code that every
input reaches still stops the translation.

### Names in contracts

A contract can name parameters, and fields as `field` or `this->field`. Lox
refuses one that would need a field hidden by a parameter of the same name. It
also refuses an integer type name such as `u32` or `uint16_t` that the program
declares anywhere outside of functions with another size or sign, or as
something else. The same holds for `result` and `old`. No name in a contract
can be a macro of the source, its own headers or the end of the unit, even if
it is undefined again.

Versions before this one, among them the commits `17b8c8d` and `9555ea1`, always
took `u32` for 32 bits. `17b8c8d` also read `this->s.a` as the field `a` of a
parameter `s`. Repeat any `lox assess` result with inline contracts that they
gave. `lox model` and `lox claims` do not read contracts.

A parameter's name always means its value before the call. If the body can
change a parameter `x`, an `ensures` clause must say `old(x)`, since `x` alone
could be read as the value after it. Taking a reference or the address of `x`
counts as a possible change.

### Concrete templates and standard sequences

Select an instantiated function or method by its concrete name, for example
`lox assess tests/cpp/templates.cpp --only 'minof<unsigned int>'`.
The definition must be instantiated by a visible call. A caller's
`instances` lists the specializations that were inlined. Each claim covers
only the specified arguments of the template.

`sizeof` works for integer types and arrays of them, whose sizes both compilers
confirm before each run. With it, `if constexpr` can select a branch by the size
of a type, as in the [type cases](tests/cpp/types.cpp). The size of any other
type stops the translation, since FTLC can lay it out differently.

The [container cases](tests/cpp/containers.cpp) use the SDK's own headers.
Lox recognizes canonical system declarations, then uses library summaries.
The summaries assume successful allocations and normal return. They cover
scalar `std::array`, `std::span` and `std::vector` reads, size and emptiness,
and pushes, pops and clearing on an initially empty local vector.
The [update cases](tests/cpp/updates.cpp) cover assignment, compound
assignment and increments on live elements of local arrays and vectors
via `[]`, `at`, `front` and `back`. An out-of-range `at` violates the
normal-return requirement. A write through a span is unsupported.
Fixed extents are 1–64 elements. Dynamic sequences expose the length and
first eight positions. Each read must be in a live position and inside that
prefix. Failure to prove the prefix suffices leaves the claim open.

[Range-based loops](tests/cpp/ranges.cpp) can copy scalar values from
named built-in arrays, standard arrays, spans, vectors and
`std::initializer_list`, including braced lists. Each iteration reads the
current element. Writes to future elements are visible, and `break` and
`continue` preserve the loop's scope. Structural changes to a vector being
iterated and reference iteration variables are rejected. For the original
`max_of` body Lox proves safety under `xs.size() <= 8u`. Admitting nine
elements leaves safety open at the first unmodeled read.
Neither this model nor the native tests verify the SDK implementation.

### Ownership and lifetime

The [ownership examples](tests/cpp/ownership.cpp) exercise aliases,
scalar and fixed-array allocation, moving a `std::unique_ptr`, release
and automatic cleanup at return. The [owner update tests](tests/cpp/owner_updates.cpp)
also cover [move assignment](https://eel.is/c++draft/unique.ptr.single.asgn),
including self-move, and [reset and swap](https://eel.is/c++draft/unique.ptr.single.modifiers).
For `p.reset(p.release())` the release has already emptied `p` by the
time reset checks the previous owner. Local addresses carry a generation so
an intervening scope cannot revive a reference. Heap identities survive
pointer copies and scope changes. The caller must supply valid objects
for reference parameters. Pointer arithmetic, custom deleters and exceptions
are outside this model.

A parameter `const T *p` can denote one integer or one record of the program, as in the
[pointer cases](tests/cpp/pointers.cpp). The function can read `*p` or `p->field`,
call const methods of `*p` and pass `p` or `*p` on to a function that only
reads. Contracts name them in the same way. The report's `domain` then
says that `p` denotes a live, initialized object with stable contents. So `p`
is not null and is aligned, each field that is read holds a valid value, and
nothing changes the object during the call, not even another thread. The
caller must ensure this, Lox does not prove it. Two parameters can point to the
same object. Lox refuses a function that writes to anything but its own
variables, tests, compares, stores or returns the pointer, or takes the
address of a field. It also refuses records with a base class, a union, a
bit-field, or a mutable, volatile or library member. All other pointer
parameters are unsupported.

The frontend emits [lifetime](https://eel.is/c++draft/basic.life) and
[delete](https://eel.is/c++draft/expr.delete) checks. It models the
[standard unique owner](https://eel.is/c++draft/unique.ptr.single.dtor)
with the default deleter and assumes ordinary successful allocation.
Lox also asks that every local allocation be released on every return.
This last requirement is a resource policy. Leaking storage alone does
not imply C++ undefined behavior. See the [Rats predicates](src/lifetime.rs)
and their [AnTT definitions](src/Word.antt).

### Two concurrent actors

The [publication example](tests/cpp/publication.cpp) gives `receive` a
partner using `//@ concurrent publish`. Both parameterless functions run
once after initialization. The contract can use `saw_ready` to mean that
the load read from the store in the example. That choice carries information
even when a store writes the original value.

```sh
lox assess tests/cpp/publication.cpp --only receive --out build/publication
lox verify tests/cpp/publication.cpp build/publication --only receive
lox assess tests/cpp/store_buffer.cpp --only right --out build/buffering
```

The first proof checks the result and the absence of a
[data race](https://eel.is/c++draft/intro.races) on the payload. Changing
either the release or the acquire to relaxed exposes the race. The
[store buffering example](tests/cpp/store_buffer.cpp) rules out both
loads seeing the initial zero under sequential consistency. Relaxed
operations allow the zero pair. The checker uses the C++
[atomic ordering rules](https://eel.is/c++draft/atomics.order) for this
finite fragment.

* The two straight-line actors have at most six events and no competing
  accesses from other code. Each object has an explicit literal initializer,
  one literal store and one load. Values are `bool` or 32-bit `unsigned`.
* All atomic operations are sequentially consistent, or stores use release
  or relaxed ordering and loads use acquire or relaxed ordering. The checked
  actor may guard a final ordinary payload read with an atomic load.
  Mixed SC and weaker orders, fences, read-modify-write operations and extra
  loads or stores are unsupported.
* Lox constructs a symbolic happens-before relation and checks every choice
  of which store each load observes against an independent evaluator. For
  sequential consistency the evaluator tries the actual interleavings.
  The report lists events and cases in `concurrency`. The kernels check
  the resulting word theorem. The reduction from the C++ memory model
  to this finite graph is a trusted part of Lox.

### Coverage and executable AnTT

Run `lox coverage ../pluplu` for the active FTLC translation units or
`lox coverage file.cpp --json` for a single editor buffer saved to disk.
`--only NAME` restricts the inventory, and `--out DIR` writes
`coverage.json`. No AnTT installation is required. The report is marked
`lox-coverage-1` with `proof: false` and has no verdicts.

| Model | What the reader found |
| --- | --- |
| `word` | A word body with no pending safety conditions |
| `conditional` | A translation requiring additional conditions, such as bounds, induction or ordering |
| `safety` | A supported `void` body suitable for a safety claim |
| `state` | A receiver update with the written fields listed under `writes` |
| `some_inputs` | A translation for the inputs that do not reach code Lox cannot read |
| `unsupported` | A reason the translation stopped |

The project inventory groups repeated header definitions by source location,
signature and expanded body. A file inventory follows editor locations and
takes inline loop and concurrency annotations into account. Coverage measures
translation, independent of whether a contract is present or provable.

On the Apple silicon FTLC build of PluPlu `72dc8cb`, 20 units contained
1,320 definitions. The inventory found 49 word bodies, eight conditional
ones, three for safety only, four state transitions and 1,256 outside the
fragment. Five of the word bodies are platform-dependent branches. The portable
project profile checks 43 others. The x64 Linux build has 1,352 definitions:
44 word bodies, eight conditional ones, two for safety only, four state
transitions and 1,294 outside the fragment. These counts can change with the
compiler target and checkout.

The live regression also checks the original definitions of `FK::skipped`,
`Worker::hexval` and `lit_mask` for safety, and a case-folding specification
for `Worker::hexval` on all 256 bytes. Checking `FK::spot` and
`Prelude::op` without a precondition exposes out-of-range shift counts of
64 and 32 respectively. The guarded clients pass. A failing input to an
isolated helper does not establish that a caller supplies that value.

In a project build, `definitions.json` lists each definition and its first
translation error in `word_error`. A null error means the reader can model
the body. Check `report.json` for the selected claims and kernel results.

The executable AnTT subset uses single-clause `abbrev pub` definitions with
`Bit`, `W8`, `W16`, `W32` and `W64` interfaces, positional arguments, prefix operations from
`lox.Word`, pairs, projections and earlier definitions. Products put the low
half first. See `lox model` for executable syntax. The companion proof is
ordinary AnTT and is never compiled into the native unit.

### Compare models with compiled code

The kernels check a model. No proof covers the step from the C++ source to
that model, so the tests look for mistakes there. They build the original
source [twice](tests/compiled/program.rs), with FTLC at `-O3` and with
Clang's address and undefined behavior sanitizers. Both programs run on edge
cases and random inputs, and each answer must be the one the model gives.
Inputs that violate a safety condition go to the second program only, where
a sanitizer has to stop the call. On Linux the address sanitizer does not watch
global objects, since GNU ld would then need every unit of PluPlu.

The comparison covers the proved [feature examples](tests/features.rs), the
client theorems about PluPlu and its 43 selected definitions. A
[separate test](src/random.rs) writes C++ functions of its own. Set
`LOX_SEED` for others and `LOX_BATCHES` for more than the usual four batches
of 250. About half of the functions call overloads, templates and
specializations whose answers depend on the exact type of an argument.
Agreement on some inputs is evidence for a translation. It proves nothing about
the other inputs. Up to version 0.1.0 the comparison did not know that Lox proves
`ensures result == E` as an equality, and stopped at such a rule.

### Break Lox on purpose

[A list of mistakes](tests/mistakes.rs) removes or changes one check of Lox at
a time in a copy, and some test has to fail. Two entries are marked as covered,
since another check refuses the same programs. The whole list takes hours:

```sh
LOX_MISTAKES=all cargo test --locked --test mistakes -- --ignored --nocapture
```

Give names from the list, separated by semicolons, to run a part of it. The
list covers the reader and the contracts, not the kernels.

## Rust and Rattle

Cargo and [Rat](rat.toml) use the same [Lox library root](src/lib.rs).
Keep compiler logic in safe Rust. Put reusable functions, contracts and
counterexamples in [Rats](https://github.com/querygraph/rats), shared
with Box. Lox re-exports `lox::layout`, `lox::flow` and `lox::script`.
The word representation, lowering, evaluation and code generators live in Lox.

Lox and Box share the `rats-script` rule for a complete replay. Lox checks
one summary from each kernel in order, then matches the requested names
against the actual theorem and goal names. Each theorem needs its own
report showing zero native answers and no axioms. `script::complete`
requires a nonempty request and equal counts of requested, reported and
distinct trusted results. A duplicate or an extra untrusted theorem fails
the replay. The parser stays in Lox.

| Command | What it checks |
| --- | --- |
| `make lox-test` | Rust tests and live C++ checks with FTLC and both AnTT kernels |
| `make lox-interop` | Edit and repair a real C++ rule, then run Rox work and compare on native and portable reports |
| `make lox-prove` | The Lox library and its three Rats dependencies together, then native tests and direct contracts with deliberate faults in shared and local code |
| `make lox-rox` | Safety, absence of panics, termination and every `//@` rule in the three Rats crates and the Lox signed arithmetic, lifetime and synchronization predicates |
| `make lox-rattle` | Everything in `lox-prove` plus the shared compatibility probes, recorded in `target/rattle.json` |
| `make lox-den` | The four package proofs and a standalone Rats script fetched from a signed Den |
| `make lox-features` | Exercise C++ examples and failing edits with FTLC and both AnTT kernels, and compare proved examples and random functions with their compiled code |

The live bridge compares FTLC units byte for byte with direct builds, runs
two generated implementations on 65,536 inputs each, and checks rejection
of bad masks, shifts, packing, holes, axioms, and changed artifacts.

### Rox editor compatibility

`make lox-test` also exercises the native calls used by the Rox extension.
`lox functions FILE --stdin --json` returns UTF-8 byte offsets for the
unsaved buffer. The editor writes that snapshot and its local headers to a
private directory before calling `lox assess FILE --only NAME --out DIR --json`.
Keep the `lox-functions-1`, `lox-assessment-1` and nested `verdicts-1`
formats in sync with the [adapter](editors/vscode/runner.ts).
An assessment names the Lox that made it: `"lox": {"version": ..., "commit": ...}`.
The commit is `null` if the sources of the program differ from it or Git is
missing. `lox verify` refuses the assessment of another version or commit. If
one of the two commits is `null`, it repeats the proofs and says "commit
unknown" (`"commit_known": false`), since such builds can differ.
Since version 0.1.1 an unnamed parameter is called "parameter 1", by its
position, wherever a report names it. Before, `parameters` and `types` held an
empty name. The digest of such a contract is therefore a new one. A decision
about the old digest does not cover it, so review the contract again.

Run `make lox-interop ROX=/path/to/rox` with the CLI bundled in the combined
Rox extension. The tests cover a return value, a receiver update and a
safety-only rule. From the full `lox-assessment-1` report Rox must report the
lost function and rule, then no losses after repair. It must withhold the same
proofs as "to be repeated" if the report does not name its Lox, and in the
portable verdicts, which cannot name it.

The [volume example](editors/vscode/example/volume.cpp) checks the full
cycle. Prove `limit`, change `return 100u;` to `return 99u;`, and verify
that the counterexample uses input 101. Restore the original and check
that both kernels prove it again. The combined Rox setup uses a sibling
FTLC executable. On Intel macOS the Rox runner uses the Linux x64 compiler
in Docker and restricts includes to quoted local headers.

### Check the pinned Rust sources

Use a prepared Rat 0.3.0 installation with the Rattle revision in
[rat.lock](rat.lock). For the separate Rox check,
install Rox at `.tools/rox/bin/rox`, put it on PATH or set `ROX=/path/to/rox`.
The shared checker validates the source digests, prover, target, functions
and rules before Lox saves `target/layout.rs.rox.json`,
`target/flow.rs.rox.json`, `target/script.rs.rox.json`,
`target/definedness.rs.rox.json`, `target/lifetime.rs.rox.json`
and `target/synchronization.rs.rox.json`.

### Check the proof list with a Den script

`make lox-den` needs a Rat build with `rat script` support. With no
`RAT_DEN` set, the test creates a temporary signed Den. To read an existing
Den, set `RAT_DEN` to its path or URL and `RAT_DEN_KEY` to its public key.
The test makes no changes to a configured Den.

The client requests `proof_set@0.1.0` with dialect `rats`, compares the
returned source and digest with the pinned [script](https://github.com/querygraph/rats/blob/main/scripts/proof_set.rs)
and proves the fetched file before running it in Rat's container.
The script compares the names requested with the names proved. It must
accept the complete result and reject the same result with one name removed.
Retrieving a script alone runs no code from the Den.

### Working on the shared crates

Edit [rats-layout](https://github.com/querygraph/rats/tree/main/crates/layout),
[rats-flow](https://github.com/querygraph/rats/tree/main/crates/flow)
and [rats-script](https://github.com/querygraph/rats/tree/main/crates/script)
in `~/src/rats`. Run `make prove` and `make rox` there. To adopt a change,
pin all three dependencies in [Cargo.toml](Cargo.toml) to the same full Git
revision, update Cargo.lock and rerun the Lox checks.

Rat treats Git dependencies as unproved. The [Rust tests](tests/rats.rs)
stage the locked Git tree beside a temporary copy of the Lox proof inputs
and check it against Cargo's checkout before and after each run. The Make
targets work without a sibling checkout. Running `rat --offline prove --locked`
directly uses the local `../rats` paths for development.

Use explicit results for invalid inputs. For example,
`layout::source_bit(width, count, out, left)` returns the width for padding.
Write caller-facing rules as `//@ ensures` comments. For direct Rattle
contracts, place `//%` before `#[total]`, `requires` and `ensures` lines.
The Rats tests expose those lines in a temporary Rust-dialect package
and check that the function bodies stay unchanged. The tests require the
specific proof failures for a wrong left-shift boundary, a skipped statement
that affects control flow, a checker that accepts missing evidence, an
unpaired delete, the exceptional signed quotient and synchronization
without an acquire.

The library proof checks Rattle's generated obligations. The functional
contracts cover twelve shared functions and nine local arithmetic, lifetime
and synchronization predicates. Rox checks 29 shared and 20 local rules.
The host CLI, libclang, files,
subprocesses, report handling and correspondence between Rust and C++
semantics remain outside these proofs.

## Tools and trust

Use Rust with edition 2024 support and the locked Cargo dependencies.
The tested setup uses FTLC 0.4.24 and LLVM 21. Set `FTLC`, `CLANGXX` and
`LIBCLANG_PATH` as needed. Unless you set `FTLC`, `make lox-check` and
`make lox-test` install the pinned compiler at `.tools/ftlc/bin/ftlc` on
first use. The CLI and editor build also look there.

On macOS, start the local Docker engine. Lox uses the same pinned Linux
amd64 AnTT image as the editor, starting a fresh container for each proof.
If the image is missing, set `LOX_ANTT_IMAGE` to the absolute path of
`vox-antt-linux-amd64.tar.gz` from the extension. Lox verifies the archive
before loading it, checks the image and both kernel binaries, and sends
only the proof project. A restart does not require a named container.

On Linux, put `antt` and `antt-core` on PATH or set `ANTT` and `ANTT_CORE`
to absolute paths. For an existing Linux container, set `ANTT_CONTAINER` and
use paths inside it. The runner needs a POSIX shell, tar, mktemp and sha256sum.

FTLC compiles the original code. Lox compares FTLC preprocessing before and
after compilation, then reads the typed expressions with libclang. FTLC
leaves built-in headers as includes. On ARM, Lox removes the unused x86
intrinsics include from the Clang input. This adapter, agreement of the
two compilers, the translation of typed expressions to words, word semantics
and native code generation are trusted.

AnTT checks equations between the extracted code and the specification.
For AnTT input, Lox re-extracts the generated C++ and checks it against the
original AnTT text. The runner requires both kernels, the selected theorems,
zero native extensions and no axioms. A successful run establishes those
model equalities. It cannot establish compiler correctness or the behavior
of unselected code.
