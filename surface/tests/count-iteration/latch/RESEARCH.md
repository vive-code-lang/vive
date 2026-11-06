# A local loop fact before a general range engine

Read-only reviews at `be86f130f` and `625ce686c` independently selected the same
minimal opportunity: the existing structured For's own unit-latch domain guard.
Both inspected actual Binding admission, fresh slot allocation, scalar call
snapshots, shared emission and owner trap restoration. The compiler still emits
that guard. No source, native or compile-time gain is measured here.

At a reached header/body edge, `index < captured_bound <= maximum`. Adding one
therefore stays below the domain maximum and the word modulus. [Bounds.lean](Bounds.lean)
checks those two arithmetic lemmas with Lean 4.19 using Init only; both axiom
reports are empty. Run the proof with Core's pinned toolchain:

```sh
lake --dir core env lean surface/tests/count-iteration/latch/Bounds.lean
```

Run from the repository root with the matching Lake executable available.
This proves the stated natural-number implication. It does not prove that
emitted Core establishes or preserves its premises, or that C/native execution
refines Core. It is separate from the Lean 4.35 Turing-model project.

The trusted frontend construction must supply the missing connection:

- Resolve the exact zero-based nominal domain before emission. Do not increase
  the current MAX32 admission limit.
- Snapshot the evaluated endpoint once into a fresh unexposed home and guard
  it. Body writes to the original endpoint must not affect this home.
- Keep the induction Binding immutable and its physical home distinct from
  the captured bound. Shadowed/copied values have separate identities.
- Snapshot scalar call actuals on both ordinary exits. Inline expansion maps
  each Binding to new homes; never cache a physical home on the typed node.
- Route only fallthrough/continue from a true header through the dedicated
  unit-step latch. Break/return bypass it. Keep pre-loop trap restoration.

The smallest proposed change belongs only in the For lowering branch, shared
by both emitters. No global spelling/type exception in guard(), expression
rewriting, persistent unchecked certificate or whole-program range solver is
justified. Unknown/new call-place or slot-reuse forms need their own review;
retain the guard when construction no longer supplies the premises.

The [frozen contract](CONTRACT.md) and independent literals precede optimization.
First qualify the existing guarded compiler, then compare actual before/after
products and values/effects. Entry, endpoint, ordinary arithmetic, provider and
selected-close guards must remain. Existing owner20/informed36 and host-empty
lookup controls remain separate regression gates. Structural mutations can
refute the premise or change behavior; without a graph fact checker they are
not automatically refused certificates.

Accumulator elimination is a different problem. In the historical client,
initializer0, at most3 trips and at most one validated Byte<=63 update per trip
would imply every prefix total<=189. The nominal Total type alone allows510
when two Total values are added. A general bounded recurrence needs a checked
initializer/update budget, maximum across branch arms, every partial prefix,
call effects and overflow-safe analysis arithmetic. Unsupported nested/while/
reset/callee-produced updates must fall back, not speculate.

Retain source/call/slot/instruction budgets. Fixed Reference fuel may change
when instructions disappear; qualify bounded value/effect behavior rather than
identical fuel exhaustion. Before choosing a default, measure complete checking,
emission CPU/RSS and generated graph size, then target compilation/runtime/
retained code separately. LLVM may already remove the redundant check. Source
accounting and whole-agent minimum2x remain independent gates.
