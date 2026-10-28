# Explicit private Core instances

This spelling was frozen before implementation and was rejected by D40.
The development compiler now connects it to the checked provider query.
Reference/native qualification passed at `50d3a459`; see [the evidence](README.md#surface-qualification).
The paired edition remains D41/C40 pending Core D42 and the coordinated D43/C42 update. The
[candidate vector client](candidate.surface.vive) keeps the
existing vector body and all 32 independent cases; only four private binding
declarations and their scalar formal names change.

```text
resource Numbers using release;
acquire(cap:Count) -> Result[Numbers,Refused] = vector_init[word];
push(edit numbers:Numbers, item:Item) -> Result[Done,Refused] = vector_push[word];
pop(edit numbers:Numbers) -> Result[Item,Empty] = vector_pop[word];
release(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];
```

The existing `--core-library` selects the checked provider. A target after an
explicit function signature selects a public Core procedure instance, not a
Surface body or imported Surface forwarding declaration. Initially, arguments
are explicit Core `word` specializations only. This is private transport syntax,
not a Surface numeric default or general source polymorphism. A nongeneric
target omits the brackets. Names and argument arity must match the checked query;
key/order requirements remain unsupported.

The selected finalizer determines the exact closed Core type for `Numbers`.
It must consume its sole live input owner on both ordinary exits. Optional
initially vacant word results retain the existing result-slot/singleton rules.
Every other operation on this resource must explicitly select a Core target
with the same closed owner type and the declared acquire/edit/take occupancy.
An ambiguous or missing mapping rejects; declaration order is irrelevant.

The initial representations are `buffer<word>` and opaque unanchored ordinary
nominals instantiated with words. No construction, borrowing, foreign or host
authority is inferred. Surface resource identities remain distinct even when
their Core types match. No runtime type tag or adapter wrapper is added solely
to implement this source distinction.

Scalar inputs are still copied left to right; the explicit profile permits a
callee to consume those temporary copies. Existing implicit owner/transition
bindings retain their D40 admission gates. Explicit transition targets remain
unsupported in this slice. Reject borrowed/scoped/paired/host-owned owners,
unresolved or mismatched type arguments, inaccessible targets and nonterminal
finalizers such as `vector_release_empty`.

Qualification must include module-private bindings and same-representation
resource identities; otherwise reject that route explicitly instead of silently
falling back. Reuse the complete vector allocator/value/drop corpus, add deque
holdouts, and retain admitted wrong-code and custody-refusal controls. The
[protocol](PROTOCOL.md) specifies the behavior and accounting boundaries.
No minimum token gate is claimed by this candidate.

`replay.py` exercises the original 32-case vector oracle without an adapter,
the frozen FIFO/resource/module holdouts and admitted wrong-code controls under
both call strategies. It requires a clean recorded source revision and coherent
Core tools; an unfinished or failed run is not qualification.
