> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E1 — Rust cross-crate generics, inlining, LTO and argument ABI (observed)

Toolchain: `rustup run 1.98.0 rustc` = rustc 1.98.0 (88d9e12ae 2026-08-18), LLVM 22.1.8, host x86_64-unknown-linux-gnu.
Disassembler: llvm-objdump 22.1.8 from the same toolchain's llvm-tools. Commands: `run.sh` (each `raw/B*.log` starts
with the exact rustc command lines). Sources: `src/vlib.rs` (dependency crate), `src/vbin.rs` (downstream crate).
Literal expected answers were written by hand before the runs: `EXPECTED.txt`. All six variants print exactly the
expected two lines (`raw/B*.log`, section "diff ... MATCH"). No timing was measured.

Variants: B0 lib O0 / bin O0; B1 lib O3 / bin O3 (default thin-local LTO); B2 lib O3 **incremental** / bin O3;
B3 lib O0 / bin O3; B4 lib O3 / bin O3 `-C lto=fat`; B5 lib O3 / bin O3 `-C codegen-units=1`.

## Call structure of each downstream probe (from `raw/summary.md`, produced by `summarize.py` from saved text)

| probe (in vbin) calls … | B0 | B1 | B2 (lib incremental) | B3 (lib O0) | B4 fat LTO | B5 cgu=1 |
|---|---|---|---|---|---|---|
| `add_generic::<u64>` (generic) | call to instance compiled **in vbin** | inlined | inlined | inlined | inlined | inlined |
| `add_u64` (plain non-generic leaf) | call via GOT | **inlined** | **tail call via GOT** | **tail call via GOT** | inlined | inlined |
| `add_u64_hint` (`#[inline]`) | call (local copy) | inlined | inlined | inlined | inlined | inlined |
| `add_u64_never` (`#[inline(never)]`) | call | tail call | tail call | tail call | tail call | tail call |
| `add_u64_nonleaf` (calls a helper) | call | tail call | tail call | tail call | inlined (helper call remains) | tail call |
| `add_u64_ref(&u64,&u64)` | call, args spilled | call; 2 stack spills + 2 `lea` | same | same | **1-insn tail jump; callee is `leaq (%rdi,%rsi),%rax`** | as B1 |
| private `local_ref(&u64,&u64)` in vbin | call | 1-insn tail jump (by value) | same | same | merged with add_u64_ref | same |

Merged bodies: at O3 `probe_generic_u64`, `probe_generic_ref_u64`, `probe_hint` (and `probe_plain` when inlined) share
one address in the symbol table — identical-code merging, so separate source functions do not imply separate bytes.

## Interpretation (inference, bounded by these probes)

1. "Cross-package optimization does not exist" is **false for Rust** as a blanket premise. Generic items are instantiated
   in the downstream crate and optimized there (B3: a lib compiled at O0 still yields an optimized inlined instance).
   `#[inline]` items carry MIR downstream. Small non-generic leaves are inlined automatically, matching the pinned
   source `cross_crate_inline.rs` (leaf, ≤ threshold `Sometimes(100)`; off when the *dependency* is built incrementally
   or at O0). Fat LTO inlines across crates except where `#[inline(never)]` forbids it.
2. The real limitation is narrower and configuration-dependent: a non-generic non-`#[inline]` function compiled
   under the defaults Cargo uses for dev builds (incremental) or at O0 is an opaque call (B2/B3); facts the dependency's
   optimizer learns are not exported unless rustc's MIR-level deduction exported them (next section).
3. The owner's ideal physical form exists **only with whole-program visibility**: `&u64` parameters are rewritten to
   `i64` values by LLVM ArgumentPromotion when the function is internal (private `local_ref` in vbin at O3, IR
   `define internal fastcc noundef i64 @...local_ref(i64 %lhs.0.val, i64 %rhs.0.val)`; and the public
   `vlib::add_u64_ref` after fat-LTO internalization: symbol type `T` in B1 became `t` in B4). The public Rust ABI
   of `add_u64_ref` remains two pointers in B1/B2/B3/B5.

## Boundary facts exported through metadata (`raw/ir_vbin_signatures.txt` vs `raw/ir_vlib_signatures.txt`)

| callee | definition attributes in vlib (O3) | declaration seen by vbin | consequence |
|---|---|---|---|
| `sum_big(b: Big)` (does not mutate) | `dead_on_return noalias readonly captures(none)` | `dead_on_return noalias readonly captures(none)` | MIR-deduced readonly crossed the boundary (rustc `deduce_param_attrs.rs`: "store them into the crate metadata") |
| `sum_big_mut(mut b: Big)` | LLVM proved `readonly` (store optimized away) | **no `readonly`**, `captures(none)` | the stronger LLVM fact did not cross; MIR saw a write |
| `add_u64_ref(&u64,&u64)` | `readonly captures(none)` | `readonly captures(address, read_provenance)` | type-based `&T` (Freeze) guarantee is weaker than the body; address capture remains possible from the caller's view |
| `add_big(Big, Big) -> Big` | `sret ... initializes((0,64))`, lhs written, rhs readonly | sret `captures(address)`; both args `dead_on_return` | large by-value values are callee-owned copies plus a return area |
| `vlib_add_cbig` (extern "C", repr(C)) | `byval([64 x i8])` both args | `byval` | SysV C ABI copies 2×64 B to the stack (probe_cbig: 24 insns) |

Caller copies (B1, `raw/B1_lib3_bin3.callees.asm.txt`): `probe_sum_twice` passes the same `Big` twice by value to the
non-inlined `sum_big`. The caller still makes **one** 64-byte copy (for the first call) and passes the original on the
last use, even though the declaration is `readonly` — `dead_on_return` says the callee owns that memory. Under fat LTO
(B4) both calls receive the same buffer, including for `sum_big_mut`, because LLVM proved it does not write.

## Limits
x86-64 Linux only here (cross-target ABI is E4). One toolchain. Tiny kernels; instruction counts are not performance.
Symbol names use the v0 mangling of this exact build. No Cargo profile defaults were exercised directly; "Cargo dev =
incremental" is a documented Cargo default, not run here.
