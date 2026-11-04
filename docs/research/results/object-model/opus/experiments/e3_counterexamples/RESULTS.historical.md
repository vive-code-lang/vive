> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E3 — When a read-only borrow is NOT interchangeable with a by-value copy (observed)

Tools: clang 18.1.8, GCC 14.2.1, rustc 1.98.0 (LLVM 22.1.8), x86-64 Linux; AddressSanitizer from each compiler.
Commands and raw outputs: `run.sh`, `raw/run.log`, `raw/run_d1_O0.log`, `raw/rust_run.log`. Expected answers were
written first in `EXPECTED_*.txt`. Where an expectation was wrong, the miss is recorded below.

## C++ (`src/borrow_vs_value.cpp`): 8/8 cases match `EXPECTED_borrow_vs_value.txt` for clang/GCC × O0/O2

| case | by `const&` | by value | what it shows |
|---|---|---|---|
| C1 `&a == &b` with `f(x,x)` | 1 | 0 | identity observation without escape distinguishes the conventions |
| C2 write through `int& out`, then read `const int& a`, `f(x,x)` | 7 | 1 | `const&` does not mean "unchanging during the call"; aliasing with a mutable path |
| C3 `mutable` member through `const Counter&` | callee sees 2, caller's object now 2 | callee 2, caller 0 | interior mutation is visible to the caller only by reference |
| C4 callback mutates the referent mid-call | 12 | 11 | re-entrancy through an unknown callee changes a borrowed value |
| C5 `b = rotate(b)` (result returned via hidden `sret`) | correct `[2..8,1]` | — | clang O2 passes a **temporary** as `sret` (`leaq 16(%rsp),%rdi`, source `80(%rsp)`) and copies 64 B back (`raw/run.log` asm excerpt) |
| C5' explicit out-param `rotate_into(&d,&d)` | `[2..8,2]` | — | if a compiler wrote results directly into an aliased result slot, this is the wrong answer it would produce |
| C6 address-derived value returned (`uintptr_t`) | equals caller address | n/a | address *observation* differs from escape: nothing is stored |
| C7 callee takes `&` of its **own** by-value copy | 10 | 10 | address taken locally, no caller identity: convention-independent |

Clang O2 also produced `read_around_ref...specialized.1` (function specialization on the constant callback argument),
a calling-context specialization comparable to Vive's `ContextCalls`.

## Lifetime / suspension (expected to FAIL under ASan)

| case | expectation written first | observed |
|---|---|---|
| D1 `const int& r = std::max(1,2);` then read `r` | ASan stack-use-after-scope | **clang -O1: NOT detected** (printed `r=2`, exit 0 — expectation missed; optimization folded the read). clang -O0 and GCC -O0: `ERROR: AddressSanitizer: stack-use-after-scope`, exit 1. GCC `-Wall -O2`: static `-Wdangling-reference` warning. |
| D2 C++20 coroutine `Task use_later(const int& a)` resumed after caller's local died | ASan stack-use-after-return, "needs `detect_stack_use_after_return=1`" | `ERROR: AddressSanitizer: stack-use-after-return ... READ of size 4`, exit 1 — **also without the option** (my "needs" assumption was wrong for clang 18's default) |

So a dynamic detector's result can depend on the optimization level (D1). That is an argument for static
escape/lifetime rules at the source level rather than relying on testing.

## Rust (`src/rust_cases.rs`, `src/reject_*.rs`)
- Run output matches `EXPECTED_rust.txt` at O0 and O3: `R1 same(&x,&x)=true same(&x,&y)=false`; `R2 read_around=12`
  (a `&Cell<u64>` changes during a callback); `R3 b=rotate(&b)=[2, 3, 4, 5, 6, 7, 8, 1]`.
- Static rejections (literal first error lines): `error[E0502]: cannot borrow `x` as mutable because it is also borrowed as immutable`;
  `error[E0515]: cannot return reference to local variable `local``; `error[E0597]: `local` does not live long enough`
  (thread spawn). Control `std::thread::scope` version accepted and printed `scoped=6`.
- LLVM IR parameter attributes at O3 (rustc emits the type-based ones; LLVM's FunctionAttrs adds the inferred ones):
  - `read_frozen(&u64)`: `noalias nofree noundef readonly align 8 captures(none) dereferenceable(8)`
  - `same(&u64,&u64)` (compares addresses): `noalias ... readonly ... captures(address) dereferenceable(8)`.
    LLVM's own lattice separates **address observed** from **escape** (`captures(address)` ≠ full capture).
  - `read_around(&Cell<u64>, &dyn Fn())`: `%c` is `noundef nonnull readonly align 8 captures(none)`, with **no `noalias` and
    no `dereferenceable`**. Interior mutability removes the aliasing promise, even though this body never writes `c`.
  - `rotate(&Big) -> Big`: return through `sret` marked `noalias writable writeonly initializes((0,64))`. Rust's
    ABI requires the caller to supply a non-aliasing result slot, as clang did for C5.

## Consequences for the design question (inference)
A source "read-only borrow" can be lowered to a by-value copy only if the language rules, or a proof, exclude all of:
(1) concurrent or reentrant mutation of the referent during the call (C2, C4, R2); (2) interior mutation (C3, R2);
(3) observation of address identity (C1, C6, R1); (4) retention beyond the call (D1, D2, E0515, E0597); and
(5) result-slot overlap (C5). Item 7 shows the converse: a callee that takes the address of its own copy imposes
nothing on the caller. These are distinct properties and should not be merged into one "escapable" bit.
