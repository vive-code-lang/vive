# Public envelope returned Source calls

Implemented bounded S-MODULE-022 after nested owning actuals (#444). The [paired rule](../spec/SPEC.md#s-module-022) and [verified qualification](../../docs/research/results/public-envelope-call-returns-linux-20261117.json) define its scope. Existing signatures already describe an exact public stored nominal; an ordinary helper should be able to return a visible checked Source call consuming its original formal. Example: `pub forward(take held:w.WriteState,before:Guard,inner:p.Guard)->w.WriteState { checked:Tiny := Tiny(before); return p.relay(held,inner); }`.

Caller may be private or public. Callee may be private in the same module or public through ordinary imports. Reuse exact stored mapping, equal input/result Source nominal, one explicit take from original formal, scalar extras/prefix and normal procedure/signature evidence. Existing acyclic/depth checks validate all stages; do not require leaf-body ending form. Public closure and private import rules still apply. Same physical layout is insufficient; no provider/finalizer authority transfers to a wrapper. Keep raw-resource direct-provider and private-nominal S018/S019 profiles separate. Public native owning roots still refuse S_ENTRY.

The former provider-only/named-formal gates now defer eligible syntax to existing resolved type/mode/origin checks. The implementation reuses ordinary return lowering and adds no IR or call transport. Resolver syntax deferral is not authority. Existing returned-call lowering, custody and graph validation remain required.

The independent packet at ../tests/modules/public-envelope-call-returns freezes four Source visibility profiles and six reused writer contexts, including prefix-before-transfer, inner and after-return traps. A local two-stage Source chain rejects leaf-only exceptions. Literal full-actor references, exact public APIs/finalizer origins, nominal/mode/origin/visibility/provider/cycle refusals and late selected Code64 refinement precede targets. Whole-list entry traces are not added; terminal counts cannot prove helper entry. Retain the older frozen public-source-call refusal unchanged and qualify additive admission separately.

This completes an ordinary composition edge; it is not a new resource connector. Wider loop-carried duties/protocol phase obligations stay planned. No novelty, token/performance/whole-task gain or native theorem is established. Future integration uses Conventional Commits, e.g. feat(surface): compose public stored envelope returns.

## Development checkpoint

The development implementation now defers the direct returned-call shape to
resolved type/origin/mode checks and reuses ordinary return lowering. Imported
public targets use the linker's original canonical visibility metadata, because
linked declarations hide imported function exports. Private targets require the
same checked unit. The four-profile prebuilt baseline preserves four successful
controls and four expected S_UNSUPPORTED candidate refusals. Build and 44 focused methods pass at `5e3266e10`. At `cd266a079`, the
representative public/imported gate passes 48 Reference/96 native observations,
and full discovery passes 2,867 tests. Other visibility profiles and chains have
Source/Core-only credit. Later arithmetic integration retains separate pins.
