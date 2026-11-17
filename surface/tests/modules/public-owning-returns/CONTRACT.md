# Direct returned public owning provider calls

This packet freezes the bounded S-MODULE-014 implementation. The earlier
standalone `S_UNSUPPORTED` authored-return refusal is preserved at `994488764` /
corrected baseline `2c245d158`; it remains historical evidence. The new admission
reuses existing lowering and checked stored transport. Standalone runtime
qualification is separate from the earlier existing-package gate.

An explicitly typed Source helper with exactly one ordinary `take` resource
input may directly return an existing checked public provider's named owning
outcome:

```vive
relay(take owner:w.Dirty)->w.WriteState {
  return w.flush_outcome(owner);
}
```

The returned call must consume that available named input and return the exact
declared nominal result. Equal payloads or physical layouts confer no identity
conversion. Private or public Source helpers may use scalar value extras and
existing scalar work before the direct return. Public helper schemas retain
qualified public closure and `surface_only`; native owning entry export still
refuses `S_ENTRY`. Public visibility grants no provider binding authority.
An importing helper calls the defining module's checked operation; it cannot
rebind it or replace its private finalizers.

Incoming owning-sum parameters, inferred carrier result contracts, bound/helper-chain forwarding
aliases, stored/named carrier returns, carrier constructors, nested owning
expressions, multiple input owners, record/view extras, nested/borrowed/pending
payloads and native owning entries remain excluded. Existing explicit matching,
retry/discard/resolution and terminal-error precedence stay authored.

## Exact transfer and failure contract

Scalar actuals evaluate before caller-to-helper transfer. A caller argument
narrowing trap leaves the original Dirty in caller custody: select
`writer_contract.drop_dirty` once, with no helper/provider entry. After helper
entry, a scalar guard trap selects that same finalizer once in helper custody.
The input transfers to the provider only after its actuals are evaluated.

On an ordinary successful provider return, its original Dirty is consumed and
the exact selected Clean/Dirty/Uncertain owner moves through the helper result
into caller selection. Relay must neither finalize the input nor select a new
normal-exit policy. A malformed `NoReceipt(Uncertain,64)` violates Code0..63:
publish no carrier/scalar result and select `writer_contract.drop_uncertain`
exactly once. Never finalize the old Dirty, call retry, interpret 64 as an
application error, or leak the selected Uncertain. The guard applies before any
result escapes the helper. The test requires selected-owner cleanup rather
than relying on scalar metadata in a package interface.

Ordinary Core refusal consumes the original Dirty, provides no carrier, and
propagates failure through relay. The provider's one Dirty discard is the only
terminal action; caller/helper cleanup must not discard it again. For all four
`TRANSFER` contexts, the scalar root returns false, publishes no words, retains
sentinel `987654321`, leaves no live owner, writes no bytes and closes once.
The first two discard Dirty once, the last releases Uncertain once; consumed
refusal has the provider discard once. A terminal Err0/Err7 also consumes its
owner; neither is permission for automatic retry or duplicate cleanup.

## Fixture provenance and future gate

`sources.py` imports the maintained public contract/client recipe from
[`public-owning-contracts/sources.py`](../public-owning-contracts/sources.py).
It changes only the flush call boundary and appends a relay; scalar-extra
variants move the existing guard to the designated call/body timing point.
The source-independent writer cases, effects and wire expectations remain in
`resources/buffered-writer/uncertainty/{CASES,WIRE}.json`, frozen at `ad72cdb1a`;
three separate cleanup controls remain at `58f0c8d1d`. This is informed reuse,
not a new independent provider/history cohort. The exact six wire values are
0, 290816, 524288, 524288, 786880 and 1048576. Distinct Unknown0 histories must
retain their distinct file/event effects despite identical scalar scores.
The later Cleaned/CloseErr7 holdout remains scripted score-only, scalar2125824.

Component tests retain the original boundary and now check admitted direct
returns plus the remaining refusal forms, including inferred-result and excluded input/alias
neighbors. The inferred result currently stops earlier with “an explicit return
contract is required”; it does not reach the explicit authored-return guard. Transfer expectations remain frozen independent data; runtime qualification
must retain actual observations separately. Invalid
recipes forecast their eventual semantic diagnostic; the current outer refusal
can mask those deeper checks. No priority among unrelated errors is promised.

Before implementation credit, run every positive and refusal recipe against the
real frontend; check exact result/API identity, private finalizer origin, closure,
one-owner/scalar-extra restrictions and native owning-entry refusal. Then run
the unchanged six histories, three cleanup controls, CloseErr7 and both new
timing contexts through both call modes, actual Core admission and Reference;
native correctness requires a separate real build/effect-observer gate. Preserve
ordinary consumed refusal and returned Code64 distinctly. Do not derive expected
scores, effects, cleanup actors or diagnostic codes from observed compiler output.
No new native, package, ABI, grant, proof, performance or whole-agent cost claim
follows from freezing this packet.

## Completed standalone gate

Receiver `6c68bd4e3` passes246 expected statuses (244zero/two missing-grant1),
40 Reference/80 native observations, including the observable entry marker.
The six histories and two cleanup controls are informed reuse; timing contexts
are recorded separately. CloseErr7 is
scripted score-only. The normal full at the same revision passes2,813 tests;
post-integration and ordinary helper-edit gates are qualified separately at9055.
The latter passes37expected statuses,2stale refusals and8nativeO2 observations.
Tiny(gate)→Tiny(0) intentionally changes guard behavior with exactAPI unchanged;
selected Code64 and consumed-refusal cleanup remain checked.

Retained direct-return receipts: [qualification and restoration](../../../../docs/research/results/owning-returns-linux-20261116.json).

The separate [merged integration and normal-edit receipts](../../../../docs/research/results/owning-return-edits-linux-20261116.json)
are release/download/restore verified; all earlier artifact groups are preserved.

## Exact provider forwarding aliases

The additive alias profile permits `relay = w.flush_outcome();`, optionally
public. The empty binding list forwards every formal; it does not call the
provider with zero actuals. Resolution copies the provider's parameter names,
types, modes and exact named result, then constructs the same direct returned
call as the explicit helper. It does not infer a resource contract from layout.

The target must be an already public, explicitly checked provider. The existing
resolved S-MODULE-014 gate still requires one ordinary take-owner, scalar value
extras and an existing stored nominal result mapping. Native owning entries
remain refused. Bound arguments (including scalar constants), authored-helper
targets, alias chains, incoming owning outcomes and zero-owner factories remain
excluded. Private provider visibility and defining-module finalizer authority
are unchanged. The original forwarding refusal recipe stays frozen in
`sources.EXCLUDED`; current additive tests distinguish it from remaining refusals.

The [alias qualification](ALIASES.json) passes64 component methods per Python
mode and186 expected runtime commands (184zero/two missing-grant1), with
32Reference/64native observations across inline/shared and O0/O2. The local
five-tool build and runtime share producing revision `fe3a44bec`; runner and
supervisor exit0 with stableHEAD. These repeat the six original histories and
two cleanup controls, not new independent cohorts.
[Build, component and runtime receipts](../../../../docs/research/results/owning-provider-alias-linux-20261117.json)
are release/download/restore and saved-reader verified. The earlier
explicit-helper entry marker is not an observation of an alias's authored body:
an alias has no such body. Reused file/event and selected-owner cleanup histories
must be checked through actual alias lowering before runtime credit.
