> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E5 — LLVM's inferred pointer-parameter lattice, and what a declared boundary fact buys the caller (observed)

Tools: clang 18.1.8 emits unoptimized-but-optimizable IR (`-O2 -Xclang -disable-llvm-optzns -fno-stack-protector`);
LLVM 22.1.8 `opt`/`llc` (Rust 1.98 llvm-tools) runs the passes. Commands and complete outputs: `raw/lattice.log`
(first run) and `raw/lattice_v2.log` (corrected pass syntax plus discriminating test). Source: `src/lattice.c`.

## Inferred parameter attributes (`function(sroa),cgscc(function-attrs)`, identical to `default<O3>` here)

| function body | inferred attribute on `p` | lattice point |
|---|---|---|
| `return *p;` | `readonly captures(none)` | read, no capture |
| `return *p; cb(); return a+*p` (unknown callback) | `readonly captures(none)`; IR still reloads `*p` after `cb()` | "readonly" describes this function's accesses, not immutability of the referent |
| `*p = 1;` | `writeonly captures(none) initializes((0,4))` | out-parameter |
| `return a == b;` | `readnone captures(address)` | **identity observed, no escape** |
| `return p == 0;` | `readnone captures(address_is_null)` | nullness only |
| `return p;` | `readnone returned captures(ret: address, provenance)` | escape via result only |
| `return (uptr)p;`, `g_addr = (uptr)p;`, `g_ptr = p;`, `unknown(p)` | no capture attribute (may capture) | escape |
| `unknown_noescape(p)` where the declaration is `__attribute__((noescape))` | `captures(none)` | **declared callee fact propagates to the caller** |
| `static` `callee_local(&x,&y)` (internal, one caller) | `default<O3>`: `internal fastcc i32 (i32, i32)`; Attributor: `internal i32 (i32, i32)` | by-value promotion when every caller is known |

The Attributor (`function(sroa),attributor`) adds `nonnull/dereferenceable/align` but did not reproduce the finer
`captures(address)` points in this build. Different analyses produce different lattices, so a language should not delegate
*semantic* properties to whichever pass happens to run.

## Does a declared non-escape fact on an external callee help the caller?

- Control pair (`escape_then_opaque` / `noescape_then_opaque`: `x=1; f(&x); opaque(); return x;`): **identical code**,
  both reload `x` after `opaque()`. My first design was not discriminating: the callee may write `x` during the call either way.
- Discriminating pair (`x=1; f(&x); x=2; opaque(); return x;`):
  - unknown callee: keeps `movl $2, 4(%rsp)` and reloads `movl 4(%rsp), %eax` after `opaque()`
  - `noescape` callee: drops the store and returns `movl $2, %eax`. The address did not escape, so `opaque()` cannot
    observe or modify `x`.

## Interpretation
- Production IR already separates the facts the owner's `escapable T` idea combines. Address use, identity
  comparison, nullness observation, escape through the result, and escape to memory are different lattice points,
  and they are properties of a **parameter in a particular function**, not of the pointee type.
- A declared, checked non-escape fact on a callee's *signature* lets callers in other units keep their objects
  private after the call (here it removed one store and one reload). It is modular: the caller relies on the declaration, not on the
  callee's body.
- LLVM infers these facts bottom-up from bodies. When the body is opaque (separate unit, foreign, dynamic), only a
  declaration can supply them. In C, a wrong `noescape` declaration is unchecked UB. A Vive version must be checked
  against the callee's body (or trusted only at foreign boundaries with an explicit adapter contract).
