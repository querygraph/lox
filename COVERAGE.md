# C++ coverage: where Lox stands and how to widen it

Written on 30 December 2026, after Lox 0.1.1 (`a792472`). It reviews the work so
far and proposes how to cover far more C++. Nothing here is built yet. The
public claim stays what it is: the reviewed example `FK::under`.

## The number

Lox reads PluPlu `72dc8cb` as FTLC compiles it for x86-64 Linux: 20 units,
1,352 function definitions.

| What Lox gets | Definitions | Share |
| --- | --- | --- |
| A full model (`word`) | 55 | 4.1% |
| A model with conditions to prove, a safety claim, or a receiver update | 16 | 1.2% |
| A model for some inputs (`some_inputs`) | 37 | 2.7% |
| Refused | 1,244 | 92.0% |

So Lox can say something about 108 of 1,352 functions, 8%. Two limits of this
number:

- It counts translation only. A model is not a proved contract: PluPlu has few
  contracts, and the pinned profile proves 43 helpers.
- It comes from one program, and Lox was built against that program.

The count was made on 30 December on `9f019cc`. A run from 29 December, on the
tree just before 0.1.1, gave the same class and first reason for every function.

## Why 1,244 functions are refused

Each refused function reports the first thing that stopped the translation.

| First reason | Functions | Examples |
| --- | --- | --- |
| An object that is not a named local or parameter | 278 | `Machine::tick`, `FK::tag`; 66 in `FK`, 38 in `RStore` |
| A method that writes its object and takes a reference or pointer | 236 | `Pool::give(void *)`, `FK::mk_app(V, const V *, u32)` |
| A lambda (134), or another definition that is no plain function, such as a constructor, destructor or template (82) | 216 | `Vec::Vec<T>`, `Sha256::Sha256` |
| A writable reference, or a pointer to bytes, words or `void` | 141 | `bn_new(Arena &, size_t)`, `put(RStore &, E, FILE *, int)` |
| A type without a model | 120 | `const Decl`, `const Node`, a vector of 4 `long long` |
| A call that Lox cannot follow | 117 | external, recursive, too deep, or not confirmed by FTLC |
| Construction and record shapes | 69 | several initializers, partial aggregates |
| A statement or expression form | 45 | declarations in conditions, `noreturn`, other loops |
| A virtual or volatile method | 14 | |
| Other | 8 | |

Two things follow.

**The first reason hides the others.** A function that fails on a lambda may also
write through a pointer and call `memcpy`. Removing one row of this table frees
fewer functions than its count. Nobody knows today how many.

**Four rows are one problem.** The first, second and fourth rows, and many of
the types, are the same gap: Lox has no model of memory that it does not own.
It knows local variables, parameters passed by value, integer fields of `this`,
and objects behind a pointer to const that nobody writes. PluPlu is a kernel. It
keeps its state in arenas, stores and tables, and almost every function reads or
writes them. That is 655 of the 1,244 first reasons.

## What the work so far bought

42 commits in four days. In order of effort:

1. **Not being wrong.** Most of the time after the first models went here.
   - Lox reads with Clang, and FTLC compiles. They disagree about types
     (`uint64_t`), macros (`MAP_ANON`), overloads (`abs`) and library sizes.
     Lox now refuses or reconciles each case (`platform.rs`, `choices.rs`,
     `apple.h`), and FTLC confirms every call it resolves.
   - Every model is compared with the compiled program, built by FTLC and by
     Clang with sanitizers, on edge cases and random inputs.
   - 53 planted mistakes in Lox: the tests notice 51, and another check covers
     the other 2. This found two real gaps in the tests.
   - Unknown declarations, attributes, volatile and mutable members, unions and
     bit-fields are refused with a reason, and each refusal has a test that
     checks the reason.
2. **Contracts that mean what the program means.** Names in `//@` rules are
   resolved as C++ would resolve them. Every condition names its object. An
   unnamed parameter is "parameter 2". Changed contract digests need a new review.
3. **Language features, one at a time.** Integer promotions and definedness,
   branches, local updates, loops with induction, switches, concrete templates,
   arrays, spans and vectors, read-only methods, receiver updates, ownership
   and lifetime of locals, two concurrent actors, read-only pointers to simple
   records, and models for some inputs.
4. **Reports that can be trusted later.** A report names the Lox version and
   commit that made it. `lox verify` refuses another one. Rox and Rat pinned
   `74461b2` with Box `59b1a44` for Rox 0.3.0 after a joint round on two hosts.

**What this teaches.** Item 3 raised coverage from 22 modeled definitions to 108
in about thirty commits. Each feature needed its refusal tests, comparison
tests and planted mistakes, and freed a few functions to a few dozen. The
1,244 that remain are the harder ones, and the next program starts again.
Adding features one by one does not lead to wide coverage. The ideas below
change what a model is, how effort is measured, and how cheap a safe change is.

## Ideas

Ordered by how much they should free against what they cost. The yields are
estimates from the table above, not measurements.

### 1. Measure before building: all reasons, not the first

Make `lox coverage` continue after a refusal and list every reason in a
function. Then one question has an answer before any work: "if Lox had X and Y,
how many functions would it model?" This is a small change to the reader, with
no effect on proofs. Everything below should be ranked again with its result.

Add two more programs to the inventory, so that Lox is not tuned to PluPlu
alone. Downloading other people's code needs Alexy's yes.

### 2. A model of memory with stated footprints

Today a function is a map from words to words. The proposal: a function is a
map from words and named regions to words and named regions.

- A region is an object the function can reach: `*this`, `*p`, `r`, a global.
  Its fields that the body reads become inputs. Those it writes become outputs,
  as `writes` already does for `this`.
- The contract states the footprint: `//@ writes p->len, this->used`. Lox
  proves that the body writes nothing else it can name. The report says
  nothing about memory outside the listed objects, as today.
- Two regions may overlap. Lox adds no assumption by itself. The contract must
  say `requires apart(p, this)`, and the condition appears in `domain`. The
  design for `this` exists in `DESIGN-mutating-methods.md`; this extends it to
  every writable parameter.
- Globals are regions too. A global that another thread may write needs the
  condition that nobody does, the same rule as planned for atomic members in
  0.1.2.

This is the largest single step: it is the first reason of up to 655
functions. It is also the most dangerous one, because a missed alias gives a
proved result that is false. It needs the comparison tests to pass aliased
arguments on purpose, and planted mistakes for every aliasing rule.

### 3. Use contracts at calls instead of following them

Lox inlines every callee, so it refuses external, recursive and deep calls,
and a model grows with everything beneath it.

- A callee with a proved contract is used through that contract: prove its
  `requires` at the call, assume its `ensures` after it. The report lists the
  contracts a proof rests on, with their digests.
- An external function gets a declared contract in a reviewed file, for
  example `memcpy` and `strlen`. Such a contract is trusted, not proved, and
  the report says so for every claim that uses it.
- Recursion needs a measure that decreases, in the same style as loops.

This removes 117 first reasons. Its larger effect is on size: big functions
become provable, because a proof no longer contains its callees.

### 4. Unknown values where Lox cannot read

`some_inputs` already says "this model holds unless control reaches code I
cannot read". The same idea for values: when an expression has no model, give
it a fresh unknown of its type, and list it in the report.

- A safety claim, such as "no shift out of range" or "no index out of bounds",
  often does not depend on that value. Such claims become provable for many
  functions that have no full model.
- This is only right for something that cannot write memory the function then
  reads. So it applies to expressions without writes first, and to calls only
  after idea 2 can state what a callee may write.

This would open a second column of coverage, "safe for every input", for many
functions where "equal to its specification" stays out of reach.

### 5. Lambdas, constructors, destructors

- A lambda is a function whose captures are extra parameters, by value or as
  regions. A lambda that is only called where it is written can be inlined.
  134 first reasons.
- A constructor is a function that writes every field of a new object. Lox
  already tracks field-wise initialization of locals. A destructor that frees
  owned memory fits the ownership checks.

Most of this is mechanical once idea 2 exists.

### 6. Coverage in tiers, each named honestly

One number hides too much. Report, for every program:

| Tier | Meaning | Evidence |
| --- | --- | --- |
| Read | Lox understands every statement | none |
| Safe | No undefined operation for inputs that satisfy `requires` | both kernels |
| Specified | The result equals its contract | both kernels |
| Tested | The contract held on edge cases and random inputs, in the compiled program with sanitizers | a test run, no proof |

The Tested tier can reach almost every function with a contract soon, because
the harness that runs compiled code exists. It must never be shown as a proof,
and a report must keep the two apart. This is the row design in
`DESIGN-table-rows.md`, which asks for the first three numbers before any code.

### 7. One reader instead of two compilers

Much of this week went into differences between Clang, which Lox reads with,
and FTLC, which compiles. Each difference was a way to prove a false result.
FTLC 0.4.24 lists plugins in its help. If a plugin can give types and resolved
calls, Lox could take them from the compiler that builds the program, and the
whole class of disagreements would go. I have not looked at what plugins can
do. FTLC is also at 0.5.9 now, while Lox is tested with 0.4.24.

### 8. Make a safe change cheap

Every widening needs refusal tests, comparison tests and planted mistakes. The
mistakes run builds Lox once for each mistake: 10 to 12 minutes each, about ten
hours for 53. That cost will stop coverage work before the ideas run out.

- Compile all planted mistakes into one test build and choose one with an
  environment variable. One build instead of 53.
- Run the mistakes from one queue over the available processors, as Rat
  noted for slean.
- Run only the test groups that can notice a given mistake first, which the
  list already knows.

### 9. Proof size

Models are bit-level terms, and two refusals already say "too large". Calls by
contract (idea 3) help most. Beyond that: share common subterms across a whole
function, and let the kernels check a certificate from a decision procedure
for large goals.

## A possible order

1. All reasons in `lox coverage`, and the tier table for PluPlu. Days.
2. The cheap mistakes run. Days.
3. Read-only regions everywhere: globals and members of members as inputs,
   const methods included. This is the 0.1.2 line of work.
4. Writable regions with footprints and `apart`. The large step.
5. Calls by contract, with a reviewed file for external functions.
6. Lambdas, constructors, destructors.
7. Unknown values for safety claims.

After each step: the coverage table again, on all measured programs.

## What stays out

Exceptions, virtual calls, floating point, more than two concurrent actors,
inline assembly, and anything whose behaviour the compiler may choose. Lox
refuses these with a reason. A refusal is not a verdict on the code.

## What this document rests on

- Measured: the coverage run named above, and the test results in the commits.
- Read, not measured: the examples for each row of the reasons table.
- Estimated: every yield in "Ideas". Idea 1 exists to replace these estimates.
- Not looked at: FTLC's plugins, FTLC after 0.4.24, any program besides PluPlu.
