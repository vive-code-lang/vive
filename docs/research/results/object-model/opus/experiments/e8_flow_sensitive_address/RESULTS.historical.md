> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E8 — Address-taken is not "lives in memory everywhere": what matters is the escape point (observed)

Tool: clang 18.1.8 `-O2 -fno-stack-protector -S`, x86-64. Source `src/addr.c`; full output `raw/run.log`, `raw/addr.s`.
No execution or timing; this is a codegen-shape probe.

| function | where `&acc` is taken | loop body accumulator | after the loop |
|---|---|---|---|
| `late_borrow` | after the loop, to unknown `observe` | **register** `addq %rax, %r14` across each `tick()` | store `8(%rsp)`, call, reload |
| `early_escape` | before the loop, to unknown `observe` (may capture) | **memory** `addq %rax, (%rsp)` every iteration: each unknown `tick()` may read/write the escaped `acc` | reload |
| `early_noescape` | before the loop, to `__attribute__((noescape)) observe_ne` | **register** after one reload (`movq 8(%rsp), %r14`) | register |

## Interpretation
- The cost of taking an address is flow-sensitive. It depends on whether, and where, the address *escapes* to code that runs later
  (here the unknown `tick()`), and on what the borrowing callee *declares*. A whole-procedure "address taken ⇒ place"
  rule is a safe over-approximation, but it is the most pessimistic point of this spectrum.
- Vive Core currently applies that over-approximation inside its own SSA (`core/Vive/Core/SSA/Build.lean:153-154`,
  "Address-taken words stay in places for the lifetime of the procedure"). Because Core emits C, clang still recovers the
  register form downstream when the C is analyzable, as in `late_borrow`. The loss is therefore mainly in **Core's own** SSA facts:
  constant/word propagation, bounds and difference facts, and `ContextCalls`' literal-argument grouping, which reads
  `graph.valueAt?` [inference from the bundle; not measured in Vive].
- Core's checker already knows loan scopes (call-scoped borrows, no escaping loans in the admitted profiles). That
  is exactly the information `early_noescape` gets from a declaration, which makes a bounded flow-sensitive promotion feasible
  (see the Core C1 stage in `report.md`).
