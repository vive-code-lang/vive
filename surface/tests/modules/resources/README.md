# Encapsulated resource modules

Source checking and both emitters implement this frozen contract; full-flow
native qualification is still pending. It
reuses the unchanged [42-case nested-owner oracle](../../resources/nested/cases.json)
and its independent physical-file observer. No expected output comes from the
Surface compiler. Both root variants and both public entries must preserve every
literal word, event, close count, live-handle state and trapped-output sentinel.

The first boundary exposes public scalar inputs and copyable outcome results.
Resource declarations, owner parameters, provider prototypes and finalizers stay
private to their defining Surface module. Both modules deliberately declare
`Lease`, `finish` and the same helper names. The entry shadows provider names
with unrelated scalar helpers; the clean root removes those shadows.

Canonical Surface identity and provider identity are different responsibilities.
Keep `worker.Lease` distinct from `mirror.Lease` in source checking. Bind each
private declaration by its original name to the one explicitly supplied, checked
Core library. Record the resolved provider procedure/type in the call plan;
generated cleanup must call that procedure, never an importer helper or a
Surface qualifier rendered as an unreviewed Core name. The existing public Core
query remains the authority: Surface visibility grants no private Core access.

The [refusal freeze](rejections.json) covers private access, public owners and
prototypes, nominally different reports, invalid unused bodies, missing provider
declarations and outer-first consumption. An omitted Core library must reject.
Keep the existing owner modes, two-live-owner LIFO bound and prohibition on
acquiring helpers while a caller owner is live. Do not widen them by linking.
Imported owner-transition sums, public custody, borrowing, generic providers and
multiple Core libraries remain outside this first module boundary.

Require real Core admission and Reference/native execution under both call
strategies, Clang/GCC O0/O2/ASan+UBSan, with no sanitizer execution diagnostics.
Missing or wrong declaring-module foreign grants must reject with empty output.
An admitted wrong-physical-owner mutation must fail the independent value/event
oracle even when finalization counts stay correct. Physical provider faults and
cancellation retain their separate, unsupported guarantees.

Closed APIs must expose only public value contracts, while complete source
revisions include private dependencies. All loaded bodies are checked. Aliases
must not change nominal identity or provider binding. Context retrieval and
root-only edits retain their existing Core-validation/trust limits. The edit
writer has no provider argument and must refuse to certify or apply this graph;
read-only context accepts an explicit checked provider. A source revision does
not bind the external library or authorize foreign execution.

This boundary enables checked reuse; it is not a token-saving claim. A later
comparison must include all wrappers, declarations, provider source and the
strongest qualified handwritten Core control. Preserve the original single-file
resources and their source-pinned evidence, including the broader SSH catalogue.
