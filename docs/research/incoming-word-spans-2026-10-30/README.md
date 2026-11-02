# Incoming word spans: library helpers and the compiler boundary

At [published source `d1986974bcc4c0667d936144e650b39d4b1b824e`](https://github.com/vive-code-lang/vive/commit/d1986974bcc4c0667d936144e650b39d4b1b824e), joined workers can borrow an incoming read-only word `span`. The change reuses the existing view representation, native entry checks and join runtime. Two manual source passes found no implementation defect in that bounded change. The review also found a stale VC-005 summary; Core corrected it before publication.

“Incoming” is relative to the procedure containing the join. A caller can form local word spans and pass them synchronously to a library helper. That helper's live span formals can enter its joined workers. The caller retains its source loan across the ordinary call, and both workers join before the helper returns. Direct capture of a local span remains excluded.

## Source under review

| Record | Immutable Git source |
| --- | --- |
| Baseline model/native review | `bb4a59095369dc6db7ec940e81a1f0c1b2ba0499` |
| Frozen five-file donor | [`66f725ce1d776124acf511e5f55f57e95a4ec61d`](https://github.com/vive-code-lang/vive/commit/66f725ce1d776124acf511e5f55f57e95a4ec61d), tree `652ab0bdefc83dfc3db5ecabc03489ada8ac5b04`, parent `66e8991b15a26e318097fada438d1f34731685bd` |
| Initial production composition | `36dbfc808beb82f078e38b864656a35b10c0e8e9`, tree `e1f95d9f0e0bc19c12cc3f93e3f9c2fe3c5dd2b6`; parents published `c6afea8742bdfa08dcacab32c2bb15c91359d45e` and the donor |
| Initial paired specification, superseded for publication | `4d8acaeedb2e5150667333f5f90e9af2dc90c064`, tree `3627c2ff895ad8638e00310a70e7888eaba25063` |
| Corrected composition on published library `8406416acbcbb1c6037848cdfb68d4e3e5017a62` | `223a8bbe594a22df42f7c6bd83dcdfceb3baf008`, tree `94a082da11ff18407a3c014d90020212cb6b16b9`; parents `840` and the original donor |
| Selected corrected paired specification | `2affe42cb33cbe6e871581ef1725bef559c24403`, tree `f3a680497f1bbb480e86d556566c535d5b2c5433`; parents `223a` and `0f2caab658636c77a9876bd154af89c6f429fd46` |

Actual Git inspection confirmed that production changes only the donor's five files against `c6`, and both initial compositions retain those five files exactly. The six files used for the earlier ABI/type review are also unchanged through the donor: `Native/HostABI.lean`, `Native/WorkerPrototype.lean`, `Native.lean`, `IR/Declarations.lean`, `ByteRanges/Guards.lean` and `core/runtime/vive_core.h` (the first five paths are under `core/Vive/Core/`). Supporting loan/call definitions retain the reviewed bodies; `Instantiation.lean` only refines an import. The extra `Effects.lean` change is a theorem about existing checks.

The corrected `840`-based carry also preserves all five donor files exactly and leaves the published stdlib, runtime and ports unchanged. Its owning compatibility JSON changes only the reviewed-source pointer and VC-005/VC-008 status text; other contract and fixture fields are unchanged. Both mirrored VC-005 rows now include incoming read-only word spans and compatible byte views while excluding direct local captures and typed slices. Core's original regenerated-spec log records 20 contracts, 42 retained features, 24 resource profiles, 499 sources and five grammar examples; the current library's 180 fixtures remain in the owner matrix. This closes the source wording finding.

## What each layer knows

| Layer | Responsibility in this feature |
| --- | --- |
| Library procedure | Chooses spans, indices, expected values and how to use the ordinary worker outcomes. A synchronous helper can expose the joined operation as a normal call. |
| Compiler admission | Recognizes the builtin host-view category and requires an original live formal of the current frame. Distinct actual slots, ordinary call/return duties and existing generic mobility obligations remain in force. |
| Compiler loan checks | Preserve explicit source borrow paths. While such a path is live, the backing root cannot pass the reviewed store, outbound move or drop checks. |
| Native entry | Converts word counts to full byte extents, validates ranges and rejects overlap involving a writer before dispatch. Two readers may overlap. |
| Join runtime | Runs the scoped workers, joins started child work, restores custody and chooses the continuation. Concurrent exports retain their existing cancellation protection. |
| Host/provider | Supplies valid live storage for the call and respects its read/write duties, including aliases outside the listed arguments. |

The executable admission change is the current-frame condition `i < q.decl.args.length && a.live && a.ty.isHostView`. `isHostView` means `span`, `bytes` or `mutbytes`. It does not include typed `slice<T>`, `ref<T>` or a generic type variable. The ordinary `mobileParams` rule is unchanged, and one actual slot cannot be supplied to both arms.

This is a compiler rule for builtin views. The library gains a reusable synchronous operation from it; no database-specific protocol or new native representation is introduced. Generic private resources, anchored records and typed-slice concurrency retain their own admission rules. See the separate [byte-window resource review](../byte-window-resource-boundary-2026-10-30/README.md) for the existing privacy/anchor/library-arithmetic boundary.

## Source loans and physical aliases

The public Reference `HostInput` runner represents word spans as word subarrays and gives byte inputs fresh byte-region identities. It cannot express a word span sharing physical storage with a mutable byte input. A successful run in that runner therefore does not exercise that physical alias case.

The separate `ByteRanges` model does express it. It converts word counts into eight-byte extents and allows overlap only for read/read. The native C entry uses the same byte-range policy. Both generated guard strategies check every pair containing a `mutbytes` view, in either argument order. Even the minimum-read span helper returns the full declared byte extent. A one-word span covers eight bytes; a one-byte writer at its final byte must be refused before scheduling.

Source slot distinctness and physical range compatibility are separate facts. Native guards cover the represented descriptors, while source loan checks protect relationships established by Vive code. The host still owns the lifetime and behavior of externally supplied storage. The separate owning export profile continues to reject parallel work.

## Exact backing theorem

`Check.borrowed_word_backing` assumes an existing `BorrowPath s root child`. For every proposed successful edge pair, it proves that the existing `Check.effect` cannot admit `store root`, `move root other` or `drop root`. The proof uses the retained root loan and the real availability checks. Core's original print record reports `[propext, Quot.sound]`.

The proposition is a general slot/loan fact: its premises do not require a word-span type or a reachable typed state. It adds no runtime guard. It does not establish a borrow path between arbitrary host arguments, physical nonaliasing, every mutation primitive or foreign-provider behavior. Existing byte-call compatibility lemmas also retain their byte-formal hypotheses.

## Evidence and limits

DefraLens inspected actual immutable source, both positive carriers, the original compact native logs, the paired result and axiom records, and the [published portable evidence note](https://github.com/openai/jeffniu-codex-workdir/blob/2e1e7dc5ae54dab47e17f3cf8ed472611deebd88/work/2026-10-24/01a16eb3-ab62-74a2-a03f-3ed9abd3dc2b-colang/concurrency-resource-checkpoint/sibling-reads/joined-workers/incoming-word-spans/README.md). A second manual pass covered admission and the new theorem. DefraLens ran no compiler, checker, proof, static check, test, native program or benchmark.

Core's qualification used targeted 247-object native-export and 117-object ordinary frontend tools. The ordinary `50366e5e` native executable matched its independent stock control; the owner reports that the proof-bearing candidate equals the tested executable. An ordinary full candidate build was not performed in that comparison.

Core records 1,568 Reference reader outcomes, 12 mixed effects and four owner lifecycles. Each of Clang 18 O3/LTO and GCC fatal ASan/UBSan recorded 1,585 calls, 1,574 scheduler attempts, 787 physical joins, three allocation attempts and two releases. A separate three-view receiver records 1,152 writable-range histories per native profile, with 480 reaching launch. The committed consumer additions cover overlapping readers, ordinary outcomes, launch refusal, disjoint read/write and refusal of a writer at a word's final byte. Those executions remain Core evidence; this review establishes source and claim boundaries.

## Publication record

The actual published commit is `d1986974bcc4c0667d936144e650b39d4b1b824e`, tree `9c825d54718ccd2db29672a6e63e8d3bb8837cfd`, with parents `a52c12e9932dcab185f2a51b49dee88707a21051` and corrected `2affe42cb33cbe6e871581ef1725bef559c24403`. DefraLens consumed the original 87,762-byte positive Git carrier and the publisher's authenticated readback observed at `2026-10-30T13:37:40.731646+00:00`, then independently checked the actual Git tree and parents.

Original `66f`, correction `0f2c`, final `2affe` and the earlier research source `c686` remain ancestors. All five frozen donor files match exactly; all 13 publication paths match the corrected source. The published stdlib, runtime, ports and prior research are unchanged against `a52`. The frozen implementation, spec correction and hosted source reviews are complete. The initial `4d8` pair is retained above as review history. These notes keep the exact `66f` admission boundary; later scalar cell/slice exploration is separate.

Detailed passes: [baseline model](MODEL_REVIEW.md), [frozen admission and theorem](ADMISSION_REVIEW.md), [native entry and fixture source](NATIVE_REVIEW.md), [work log](WORK_LOG.md).
