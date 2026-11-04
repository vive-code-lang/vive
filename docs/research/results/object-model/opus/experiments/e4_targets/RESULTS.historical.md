> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E4 — The same source signature has different physical conventions per target (observed)

Tools: clang 18.1.8 `--target={x86_64,aarch64,riscv64}-linux-gnu,wasm32-unknown-unknown -O2 -ffreestanding`;
rustc 1.98.0 / LLVM 22.1.8 `--target {x86_64-unknown-linux-gnu,aarch64-apple-darwin,x86_64-pc-windows-msvc,wasm32-unknown-unknown}`
(emit only: no linking or execution for foreign targets). Commands: `run.sh`, `raw/commands.txt`. Raw IR
signatures: `raw/c_signatures.txt`, `raw/rust_signatures.txt`; assembly: `raw/*.s`; excerpts: `raw/take16_take24_excerpts.txt`.

## C ABI (`src/structs.c`), parameter/result lowering in clang IR

| C by-value type | x86-64 SysV | AArch64 (AAPCS64) | RISC-V LP64 | wasm32 (clang) |
|---|---|---|---|---|
| 8 B param | `i64` reg | `i64` reg | `i64` reg | `i64` |
| 16 B param | two `i64` regs | `[2 x i64]` regs | `[2 x i64]` regs | **`ptr byval`** (memory) |
| 24 B param | `ptr byval` (copy at fixed stack offset) | `ptr` to caller copy | `ptr` to caller copy | `ptr byval` |
| 64 B param | `ptr byval` | `ptr` to caller copy | `ptr` to caller copy | `ptr byval` |
| 16 B result | `{i64,i64}` regs | `[2 x i64]` regs | `[2 x i64]` regs | **`sret`** |
| 24 B result | `sret` | `sret` | `sret` | `sret` |

## Rust (`src/rabi.rs`), identical IR on all four targets for the Rust ABI
- 16 B struct → two `i64` scalars; ≥ 24 B → `ptr dead_on_return noalias readonly captures(none)` (callee-owned copy);
  24 B result → `sret ... initializes((0,24))`; `&u64` → `ptr noalias readonly captures(none)`.
- `extern "C"` 24 B parameter: x86-64 Linux `byval([24 x i8])`; AArch64 Darwin, Windows x64 and wasm32 `ptr dead_on_return` (indirect).

## Interpretation
1. The "physical convention" of a by-value source parameter is already a function of (size, target ABI, ABI family).
   Register/memory status differs at 16 B between wasm32 and the other three targets. Any *guarantee* about register
   passing must be stated per target, or relative to a named ABI, not as a source-language property.
2. Rust's internal ABI is a compiler-owned convention (uniform here). The C ABI is the platform's. A Vive package ABI that wants
   stability needs the same split: a compiler-owned internal convention plus explicitly named foreign ABIs. The current
   Core already has this split (`CSignatures.lean`: `uint64_t` words by value, outputs/records by pointer, `bool` return,
   `_Static_assert(_Generic(...))` prototype check).
3. Even on targets that pass large structs "by value", the caller makes a copy (byval or caller-copy pointer). A
   by-value large parameter is physically a reference to a fresh copy. Avoiding the copy needs a source convention
   that says "borrow" (the callee will not mutate or retain it), not a different type.
Limits: compile-only for non-host targets; no execution or performance claims; one compiler version per family.
