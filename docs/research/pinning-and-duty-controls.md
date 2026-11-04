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
[Ordinary Python receipt](results/value-contracts/pinning/normal.json.gz) ·
[Optimized Python receipt](results/value-contracts/pinning/optimized.json.gz)

## Resource settlement remains a separate obligation

Address stability neither closes a file nor commits or aborts a transaction.
Ending a view releases that observation; it need not end the referent's duty.
The next bounded corpus must distinguish terminal success, consumed error and
retained error, including error payload zero, exact resource identity, a
dependent loan, explicit custody transfer and represented scope exits.

These controls must preserve the existing SSH example alongside files,
transactions, sockets, cursors, locks and other RP profiles. A generic fixture
does not establish any real adapter's close/commit/cancellation contract. Those
need their own scripted histories, then actual Source/Core/native observations.
Neither finite model establishes eventual release under nontermination or
process death. Both language specifications retain their existing contracts.

[Surface plan](../../surface/PLAN.md) ·
[Core qualification plan](../../core/design/value-transport-plan.md)
