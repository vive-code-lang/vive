# Checked std.vector indexed word reads

S-LIBRARY-026 admits named scalar value inputs alongside one call-scoped
immutable resource reference. std.vector.get copies a word; no Source element
reference escapes and no owner transfers on success or ordinary refusal.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen manual packet | `014c612d9292d053939077fb7f19e5c094f2f200` |
| Provider/compiler implementation | `eaae8c3bead5490412b44853fe00ba85f5272f95` |
| Core word-read helper | `eaae8c3bead5490412b44853fe00ba85f5272f95` |
| Source binding | `eaae8c3bead5490412b44853fe00ba85f5272f95` |
| Qualification source | `03fd08dc0753d9a95e776c9200f23dd5bfc90bf8` |
| Compiler tools | `eaae8c3bead5490412b44853fe00ba85f5272f95` |

## Recorded checks

Finite cohort qualified at these actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| build | 0 | seconds=76.89053529000375 |
| focused | 0 | methods=45; unittest seconds=3.179; supervised seconds=3.3522486890433356; Includes reordered Source scalar/resource arguments through unchanged genuine Core provider. |
| admission | 0 | commands=6; seconds=0.7837983529898338 |
| runtime | 0 | seconds=21.25671903602779; commands=18; Reference=12; native=24; maps=2; ELFs=4; Six independent main histories; actual ordinary Err, no optional raw guard or sanitizer run. |

## Independent scope

Build, 45 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 12 Reference and 24 native observations, two maps, both call modes and O0/O2. Six independent histories cover empty and uninitialized-spare refusal, a copied first word surviving replacement of that exact resident11->33, last/repeated reads, exact-end and UINT64_MAX ordinary Result Err with later mutation/drain/finalization. Actual raw outputs, allocation/free callbacks and zero live blocks match literal expectations; queries add no allocation. Reordered Source inputs map as [1,0] while ownerViews remains physical [0], with both emitted Core modes admitted. The original missing scalar-input bridge rejection remains retained. Optional GUARD-CONTROL is unexecuted; no new sanitizer/full-suite, escaping/generic owning-element, native owner ABI, size/performance/token or theorem claim follows.

Frozen cases, not observed output, define the expected words, ordinary refusal,
contents and allocator/cleanup results. Independent histories must stay distinct
from repeated call/optimization treatments. Only the recorded cohort earns credit;
no extra guards or snapshots are inferred from the getter signature.

## Mapping and lifetime boundary

Exactly one immutable resource reference and all named scalar word inputs must
be retained on both ordinary exits and carry no loan metadata. matchInputs covers
the complete input frame exactly once; ownerViews contains only the mapped
reference index. Scalar arguments retain their existing snapshot/value convention.
Length and capacity calls with no extra scalar inputs keep their earlier mappings.

The word helper borrows a local cell, copies it with ref.word and drops the cell
before success return. Bounds refusal leaves no live cell. The outer resource
reference is dropped on both continuations before guards/publication/cleanup.
A returned word is independent of later vector mutation; an uninitialized spare
slot is not a valid index. No generic or owning element is copied.

Earlier [length](../vector-views/QUALIFIED.md) and [capacity](../vector-capacity/QUALIFIED.md)
qualifications keep their own pins and observations. General stored/escaping
borrows, additional owner/view/composite inputs, native owner entries and
performance/size/token/native-proof claims remain excluded.

## Retained receipts

`.research-cache/evidence/vector-get-linux-20261118-local` retains actual results.

All four owned ELF hosts retired, recovering 98304 allocated bytes (84032 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

## Next work

Author a reusable Source-only vector search helper over len/get and existing while loops, keeping Found/Missing/read-refusal outcomes explicit, original owner custody and exact nominal contracts. Qualify it without adding another Core algorithm or compiler special case; run the accumulated broad suite at the next stable integration checkpoint.
