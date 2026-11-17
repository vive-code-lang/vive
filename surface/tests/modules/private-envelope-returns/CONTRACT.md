# Candidate private exact stored-envelope return

Unimplemented/unrun at freeze. Both helper and returned carrier nominal remain
PRIVATE. One explicit take of already checked/mapped Delivery, scalar value
extras, and an explicit result of exactly that same nominal. The helper checks
Tiny(gate), then its FINAL statement is exactly `return held;`, naming its input
formal. No public permission, result inference, construction, alias return,
direct returned helper call, new provider/representation or native owner ABI.

This lets a private validation stage transfer an optional owning envelope intact
for later policy selection, instead of forcing every stage to settle it. Existing
Delivery Empty/Granted(Ticket)/Denied(Value), issue and settle are unchanged.
The scalar control checks the same gate while its caller retains the envelope;
the candidate takes, checks and returns it. Both callers then perform a separate
Tiny(caller_gate) and the same original match policy. Returning transfers custody;
it does not finalize, duplicate, retag or manufacture the selected resource.

CASES.json freezes nine contexts: original normal inputs Empty10/Granted42/
Denied29, then two additive guard placements across those same three stimuli.
Normal words remain [0,11], [0,42], [0,7]. Either guard1 traps false/[] and retains
both native65261 sentinels. A Granted trap must settle only the selected Ticket;
Empty/Denied traps have no Ticket terminal. The existing observer can check full
words and held elements, not independently count finalizers or helper entry.
NEIGHBORS freezes public, omitted/nonexact outputs, old-name/second use, alias/
constructor/direct-call return exclusions and missing/duplicate consumption.

Static current refusal: Ownership/Signatures.lean:90-105 recognizes named incoming
owners but requires scalarReturn; the explicit Delivery result fails that gate.
No target admission has run for this packet. After that narrow gate is relaxed,
existing Check.returned:162-175 consumes a named linear return and Lower:386-396
removes its duty and publishes its existing physical carrier. Recheck actual
Core admission/emission rather than assuming those generic paths suffice.

Implementation scope: admit only this exact private nominal/input/result/return
form, with existing scalar-prefix and ordinary custody checks. Require the stored
provider map in the resolved check. Keep resolved publicOwning/directStoredReturn
and Resolve.Contracts public outcome-return guards unchanged; public WriteState
passthrough is NOT admitted. Existing #431 product/Result handling is separate.
Caller matches returned Delivery under both inline/shared modes; native entry of
relay_delivery itself must still refuse, while scalar receive uses ordinary ABI.

Root owns actual baseline, implementation, unit/spec work and later Reference/
native O0/O2. No source/compiler/tool/HEAD changes during the active full hold.
Suggested commit: `test(surface): freeze private envelope return cases`.
