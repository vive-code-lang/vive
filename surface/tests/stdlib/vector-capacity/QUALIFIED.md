# Checked std.vector capacity

S-LIBRARY-025 adds a Core library accessor and Source binding over existing
immutable capacity semantics. Compiler tools and the S024 adapter are unchanged.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen six-history packet | `3f2b77dde9818b015dfce3dbc9cbb327b48be2d6` |
| Core library accessor | `a46dfea6b493e773c1371fc6b78b68855008a27d` |
| Source std.vector binding | `a46dfea6b493e773c1371fc6b78b68855008a27d` |
| Qualification source | `17d9ad474b9b2fdbdc2f4a04902d39ad73fcff9f` |
| Compiler tools, unchanged | `4cd3c5fa3d1a37a42e592ef036f5a1ff9e6a367d` |

## Recorded checks

Finite cohort qualified at these actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| focused | 0 | methods=41; unittest seconds=3.124; supervised seconds=3.2426102639874443 |
| admission | 0 | commands=6; seconds=0.7281256589922123 |
| runtime | 0 | seconds=13.168911002983805; commands=18; Reference=12; native=24; maps=2; ELFs=4; Six independent histories, actual mutation refusal; query Err unexecuted. No compiler rebuild or sanitizer run. |

## Independent scope

All 41 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: 18 commands, 12 Reference and 24 native observations, two maps, inline/shared O0/O2. Six independent histories check empty capacities0/4, exact reserve growth1->5, retained spare4, live-element shrink floor5->2 and refused contraction retaining5 with contents intact. Source ChangeRefused publishes the actual mutation Err. Actual capacity queries add no allocation; observed raw outputs, request sizes, completed free callbacks and zero live blocks match literal expectations. The capacity getter always succeeds, so its runtime ordinary Err remains unexecuted. New contraction-aware observer preserves earlier observers; compiler binaries are unchanged. No full-suite rerun, sanitizer, indexing/escaping borrow/native owner ABI, size/performance/token/native theorem claim follows.

The six separately authored histories distinguish empty capacity zero, empty
reserved capacity four, exact reservation to five, spare capacity four, successful
contraction to two and refused contraction retaining five. Expected capacities,
contents and allocation/free events must remain the frozen literals; repeated
call/optimization treatments do not create additional independent histories.

The contraction-aware observer records real raw results and free callbacks. It
does not modify or replace the earlier observers. Capacity is an element-slot
count, not length, bytes, backing identity or a finalizer-order report. A selected
query does not allocate or change elements; surrounding explicit library calls
retain their ordinary success/refusal policies.

## Boundary

The S024 exact single-owner, retained-reference, scalar-result, readonly and
both-exit temporary-drop rules are unchanged. No compiler build or new permission
is needed for this library accessor. Complete Source/emitted-Core admission and
the dedicated execution receipts remain necessary qualification gates. Earlier
[length](../vector-views/QUALIFIED.md), [split](../vector/QUALIFIED.md) and
[shrink](../vector-shrink/QUALIFIED.md) cohorts keep distinct pins and observations.
No general indexing/borrow/generic/native-owner API, full allocation/exhaustion,
performance, size, token or native theorem result follows.

## Retained receipts

`.research-cache/evidence/vector-capacity-linux-20261118-local` retains the actual results.

All four owned ELF hosts retired, recovering 90112 allocated bytes (76192 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

## Next work

Add nonescaping indexed word reads: exactly one immutable resource view plus checked scalar value inputs, using a word-only Core helper that drops its element reference before returning a copy. Preserve empty/end/MAX-index refusal, original owner custody, later mutation and snapshot behavior; general escaping/owning-element borrows remain separate.
