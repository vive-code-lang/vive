# Pinning, places and resource duties

The [value-use review](value-use-and-call-transport.md) separates storage
stability, access permission and lifecycle obligations. The first
[read controls](read-contract-controls.md) leave those judgments open. This S1
continuation gives them independent literal histories before adopting language
rules. The models choose no new Vive syntax, default, ABI or inference policy.

## Stability belongs to the referenced storage

The [pinning corpus](../../tests/value_contracts/pinning/README.md) distinguishes
a logical object, its storage place and the handle naming it. An explicit handle
transfer preserves the referenced object's place. Relocation moves that storage
and requires releasing its pins and loans. A pin alone permits changing the
payload; a shared loan additionally prevents writes. A loan's exact object and
optional pin dependency matter even when two objects contain the same value.

This fixture's handles and loans designate object identity, so an already
borrowed handle may move without moving its referent. Current Core may impose
stricter owner-slot rules. This is a prospective comparison contract, not an
extension of implemented Core admission. Explicit unpinning before destruction
is also a chosen fixture protocol, not a universal implication of pinning.

| Question | Required observation in this profile |
| --- | --- |
| Move a separate handle while a loan exists | Same object, place and value; the loan remains live |
| Relocate storage with a pin or loan | Refuse and preserve the complete state |
| Write pinned storage without a loan | Admit; pinning does not freeze the payload |
| Use B's pin for equal-valued object A | Refuse; matching data does not substitute identity |
| Drop one of two shared loans | Keep the other loan and the owner |
| Unpin with a dependent loan | Refuse until that loan ends |
| Unpin with an independent loan | Admit; the remaining loan still prevents relocation/destruction |
| Destroy an object with a loan but no pin | Refuse; checking pins alone is insufficient |
| Access an unrelated object | Preserve its independently permitted operations |

Twelve histories and 78 checkpoints were frozen at `7cbbb0caf` before model
`e1a46765e`. Independent Astra static review accepted those outcomes and found
three missing coverage families. The separately frozen additions at `b25405cec`
add three histories and nineteen checkpoints after that model. They are informed
post-model controls, not blinded holdouts. The report keeps both groups separate.

All 97 checkpoints match in normal and optimized Python. Four regression groups
and fourteen targeted fault witnesses cover baseline behavior, crashes,
malformed fixtures and exact optimized-interpreter observations. A tool error
cannot count as a semantic mutation detection. Multiple pin tokens for one
object, arbitrary alias graphs, native pointers and concurrent access remain
outside this bounded profile.

[Qualification summary](results/value-contracts/pinning/summary.json) ·
[Ordinary Python receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/pinning/normal.json.gz) ·
[Optimized Python receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/pinning/optimized.json.gz)

## Resource settlement is independent of representation disposal

Address stability neither closes a file nor commits or aborts a transaction.
Ending a view releases that observation; it need not end the referent's duty.
The [duty corpus](../../tests/value_contracts/duties/README.md) now freezes those
distinctions independently of the model. Terminal success and a declared consumed
error settle a duty. A retained error, including code zero, consumes the old
binding and publishes a new binding to the same unsettled instance. Ending an
observer is a different event. Both represented scope exits require settling
local duties or transferring them explicitly to declared caller outputs.

| Case | Required observation in the duty fixture |
| --- | --- |
| Retained terminal error zero | Preserve the error, exact instance and obligation under a replacement binding |
| Consumed terminal error | Preserve the error; refuse a retry using the consumed binding |
| Dispose an unsettled protocol representation | Refuse; disposal is not a terminal action |
| Finish A while declaring expected instance B | Refuse before an adapter event |
| Release a borrowed observation | Keep the owner's obligation |
| Finish an unrelated resource while A has a borrower | Admit; do not globally freeze all resources |
| Return ownership, then exit with an error | The caller still owns the exact returned duty |
| Use a caller-output name as a local binding | Refuse even before scope exit |
| Acquire A, fail to acquire B | Settle A; create no duty for B |

Thirteen histories and 56 checkpoints were frozen at `d3f7c7b60` before model
`26aa69f56`. Independent Astra static review accepted the literal outcomes and
identified transfer/error-exit gaps. Three separately frozen informed additions
at `3df74314c` contribute thirteen more checkpoints. The report retains original
and post-model groups separately. All 69 match in ordinary/optimized Python;
eighteen targeted fault witnesses and four regression groups pass, including
ordered-event corruption and erased error-zero checks under optimized Python.

Caller custody transfers immediately in this fixture and survives either
represented exit. A replacement names a currently vacant local slot, distinct
from the still-occupied input at preflight; this is not global name freshness.
General naming/reacquisition combinations and remote completion remain outside
the qualification. These are exact resource controls, not a selected policy
making every scalar linear.

[Duty summary](results/value-contracts/duties/summary.json) ·
[Ordinary Python receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/duties/normal.json.gz) ·
[Optimized Python receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/duties/optimized.json.gz)

## Fresh integration of the implemented retained-owner subset

A separate run at `c93f138fc` rebuilt Core's `vive`, `nativeC` and `declarations`
with Lean 4.19.0, preserving unified-requirement source `f36e106b3`. It replayed
the unchanged 24-case [retained-owner Source fixture](../../surface/tests/transitions/retained/README.md),
whose original controls predate these models. Both inline/shared strategies
pass 48 Reference and 144 native observations with Clang 18.1.8 at O0, O2 and
ASan/UBSan. Seven Source refusals, four foreign-authority refusals and the
admitted cause-discard source edit also pass their independent checks.

This is actual Surface → admitted Core → Reference/native execution of an
existing implemented profile, using an instrumented synchronous provider.
It is separate from the prospective pin/duty instructions and supplies no
general loan, pinning, OS, cancellation, native-refinement or database guarantee.
The legacy replay ran with Python optimization explicitly disabled; its
assertions were active. The new finite model checkers also qualify under
optimized Python through explicit checked exceptions.

[Integration context and limits](results/value-contracts/retained-native-context.json) ·
[Complete normalized observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/retained-native.json.gz)

These controls must preserve the existing SSH example alongside files,
transactions, sockets, cursors, locks and other RP profiles. A generic fixture
does not establish any real adapter's close/commit/cancellation contract. Those
need their own scripted histories, then actual Source/Core/native observations.
Neither finite model establishes eventual release under nontermination or
process death. Both language specifications retain their existing contracts.

[Surface plan](../../surface/PLAN.md) ·
[Core qualification plan](../../core/design/value-transport-plan.md)
