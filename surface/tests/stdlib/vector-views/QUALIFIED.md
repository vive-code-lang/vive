# Call-scoped std.vector length queries

S-LIBRARY-024 opens one temporary immutable reference over the original Source
owner for a checked call. It adds the std.vector len binding and fixes readonly
view-to-edit/take forwarding. General stored/escaping borrows remain unsupported.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen packet | `02619e7048cae15b4d718647937b5c4773f508f3` |
| Implementation | `4cd3c5fa3d1a37a42e592ef036f5a1ff9e6a367d` |
| Production module | `82241094d72e3fedadcf604b1a22db99c6eb593a` |
| Qualification source | `40fd5e348e133fb37124a4bcb82aa7db05c3865a` |
| Compiler tools | `4cd3c5fa3d1a37a42e592ef036f5a1ff9e6a367d` |

## Recorded checks

Finite cohort qualified at the recorded actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| build | 0 | seconds=103.25406302901683; Earlier unknown-target and syntax failures preserved. |
| focused | 0 | methods=39; unittest seconds=2.822; supervised seconds=2.9512054980150424; Earlier two failed focused runs preserved; corrected public qualification then reference disposal. |
| admission | 0 | commands=12; seconds=1.6813856459921226 |
| runtime | 0 | seconds=73.25488069100538; commands=36; Reference=28; native=56; main_Reference=24; guard_Reference=4; main_native=48; guard_native=8; maps=4; ELFs=8; Six main histories; separate raw provider-payload guard. No runtime ordinary Err or sanitizer run. |

## Observed scope

39 focused methods and all 12 Source/API/emit/Core admission commands exit 0. The finite matched lifecycle replay exits 0: 36 commands, 28 Reference and 56 native observations, four source maps, inline/shared calls and O0/O2. Six independent main histories repeat across two library treatments; a separate direct Count0 length-result trap contributes four Reference/eight native observations, with untouched raw outputs and actual free callbacks in reverse allocation order where applicable. The new observer distinguishes NULL frees from released backing blocks. The actual length provider always succeeds, so runtime ordinary Err remains unexecuted; Core admits both generated continuations. The original syntax-build, API-qualification expectation and clear-versus-drop failures are preserved alongside additive corrections. No full-suite rerun, sanitizer, capacity/indexing, native-owner, performance, size or theorem claim follows.

## Readonly migration

The same original incoming view resource cannot be forwarded for edit or take.
Use an explicitly edit helper and supply edit authority when mutation is intended.
View-to-view forwarding remains permitted; local shadowing does not change the
authority attached to the original formal token.

## Boundary

The checked frame must expose one both-exit-retained immutable word-buffer
reference, no loans/extra inputs and scalar Result payloads or declared singleton
reconstruction. The lowering drops that temporary on both ordinary continuations
before guards or owner cleanup. Complete emitted Core admission is essential.
Readonly Core access is not a whole-callee purity or fault-unwinding theorem.

Only the dedicated literal cohort and its saved actual results earn runtime
credit. Earlier [split](../vector/QUALIFIED.md) and [shrink](../vector-shrink/QUALIFIED.md)
cohorts retain their exact independent pins and counts. No native owner entry,
generic/owning-element view, stored/escaping resource borrow, capacity/indexing,
performance, size, token or native-proof result is implied.

## Retained receipts

`.research-cache/evidence/vector-resource-views-linux-20261118-local` retains actual results.

All eight owned ELF hosts retired, recovering 225280 allocated bytes (197536 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

## Next work

Expose checked vector capacity through this same resource-view adapter. Add a small immutable accessor beside existing Core vector len, preserve independent capacity/reserve/shrink expectations, and qualify Source/Core/Reference/native behavior. Then continue indexed/traversal resource access without weakening checked loans or public owning-entry boundaries.
