# Indexed std.vector mutations

S-LIBRARY-028 adds only three Source aliases over existing checked Core word
instances. Insert/remove preserve order; swap_remove fills the gap from the last
word. The edited owner remains the same and Source scalar actuals stay reusable.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen twelve-history packet | `52b404ff97eef02d76c5b667c587ad33c56b144b` |
| Source std.vector aliases | `cb6fcb8ae6e7a8663cb1a8df920c2d418009fee7` |
| Qualification source | `b4a0a966e062721049c98525aed8a6267d539942` |
| Compiler tools, unchanged | `eaae8c3bead5490412b44853fe00ba85f5272f95` |

## Recorded checks

Finite cohort qualified at these actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| focused | 0 | methods=49; unittest seconds=4.687; supervised seconds=4.859191646974068 |
| admission | 0 | commands=6; seconds=0.5223271790309809 |
| runtime | 0 | seconds=23.268310988030862; commands=18; Reference=24; native=48; maps=2; ELFs=4; Twelve independent histories, Source scalar snapshots, no sanitizer or compiler rebuild. |

## Independent scope

All 49 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 24 Reference and 48 native observations, two maps, inline/shared O0/O2. Twelve independent histories distinguish ordered insertion/removal from swap-last removal, live-end insertion, empty/end/MAX-index refusal and refused growth preserving contents. Direct std.Count/std.Value caller arguments survive physical Core index edits/item consumption; Source checks the index against an independent literal and item against a separate input, then publishes item7. Actual fresh removal payloads, ordered content codes, raw outputs, allocation/free callbacks and zero live blocks match literals. Existing observer/compiler/Core/ABI stay unchanged. Prior 3062 full remains separately pinned before these aliases; no new full/sanitizer, generic owning-element, replacement, performance/size/token or theorem claim follows.

Twelve manually authored histories distinguish first/middle/end insertion,
ordered versus swap-last removal, empty/end/MAX-index refusal and denied growth.
Expected result words, ordered remaining contents, allocation/refusal outcomes
and later scalar reuse must stay independently frozen. Repeated call/optimization
treatments are observations of those cases, not new independent histories.

## Scalar and ownership boundary

Insert may consume a private item-word snapshot on success and retain it on
refusal; it never consumes the Source Value actual. Remove/swap_remove may edit
the private Core index slot without changing the caller Source Count. Existing
value-input metadata and snapshot lowering remain authoritative. Fresh success
word outputs and declared singleton insert payloads are distinct from live input
words; exact finalizer-derived owner maps and ordinary custody checks stay intact.

Live-end insertion is allowed; removal at the live end is ordinary Err(0).
Refused bounds or growth preserves the original vector. No view-to-edit, extra
owner, generic/owning element, replacement/exchange or native owner permission is
added. Earlier [find](../vector-find/QUALIFIED.md), [reads](../vector-get/QUALIFIED.md),
query and accumulated full cohorts retain their original scope and pins. A finite
MAX index/refused allocation is not a full extent/exhaustion theorem. No compiler,
Core, grammar, ABI, provider or performance/size/token/native-proof change follows.

## Retained receipts

`.research-cache/evidence/vector-mutations-linux-20261118-local` retains actual results.

All four owned ELF hosts retired, recovering 98304 allocated bytes (84192 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

## Next work

Extend call-scoped readonly resource queries beyond word buffers to existing closed ordinary Core nominal carriers, preserving exact finalizer/Source nominal identity, no-loan scalar outputs, readonly origin guards and both-exit reference drop. Inspect a genuine existing opaque-resource provider and freeze accepted/refused behavior before widening the current carrier restriction; general escaping/host-owned/anchored borrows remain separate.
