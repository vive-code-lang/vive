# Surface recovery checkpoint

Continue autonomously on shared main; no pause is active. Root Shahzad/Codex
owns tracked writes, builds and publication. Helpers use scratch only. Read
`.local/LOCAL_AGENTS.md` for the private recovery pointer. Keep private state
outside this publishable repository.

## Latest language delivery

Broad component regression at the closed facade frontier: 2,557 discovered tests, one failure - the process-group interrupt test, which passes standalone and races only under the parallel batch runner (pre-existing runner interaction, unrelated to the facade slices). All facade, binder and packet suites exit 0; the stale byte-equality and pre-addition API-set expectations exposed by the additive facade growth are now frozen-API comparisons (f1ced9cdc, 20c15c71b).

Checked deque remainder verbs (S-LIBRARY-041) are qualified at Source `406528072`, paired D337/C349. They reuse the existing Core ring operations; no compiler, Core or ABI change. Seventeen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover full wrapped-ring rotations in both directions through the head-only path with the zero-count and count-equals-length boundary no-ops and over-length refusals, swap_remove_front and swap_remove_back through the wrap with displaced values, an index-equals-length boundary refusal and surviving-order readbacks, make_contiguous with its no-op paths, suffix truncation with a beyond-end no-op, clearing and reusing the retained backing, and initial-allocation refusal. The clear Err arm is unreachable for this checked word binding. The deque facade's admissible frontier is now fully exposed: twenty forwarders plus the composed get. See the [remainder qualification](tests/stdlib/deque-remainder/QUALIFIED.md).

Checked deque edit verbs (S-LIBRARY-040) are qualified at Source `26bc66d0e`, paired D336/C348. They reuse the existing Core ring operations; no compiler, Core or ABI change. Sixteen focused methods, fourteen Reference observations and 42 native observations pass across both call modes, including ASan+UBSan. Seven new histories cover ring-wrapped swaps with refused out-of-range left, right and equal-but-invalid indices plus the same-index no-op, order-preserving removal through both the prefix and shorter-suffix branches with displaced values and an Empty past-the-end refusal, a growth-refused insert retaining the item and deque, accepted head/middle/end inserts across the wrap, a mixed composition, initial-allocation refusal, and a guard history whose full-occupancy invalid insert refuses through the index guard before any growth allocation. An independent blind derivation matched all six original rows; the guard-coverage findings of the Sol audit are addressed by the seventh history. Core names the formals left, right, index and item; scalar matching is by name. See the [deque edit qualification](tests/stdlib/deque-edits/QUALIFIED.md).

Checked vector edit verbs (S-LIBRARY-039) are qualified at Source `9e38926c9`, paired D335/C347. They reuse the existing Core buffer operations; no compiler, Core or ABI change. Sixteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover swapping the first and third residents on an exact-fit backing with a refused out-of-range swap leaving contents unchanged, clearing and reusing the retained backing, truncating a suffix with survivors readable in order, a beyond-prefix truncate that leaves the vector unchanged, boundary index swaps on a fuller vector, and initial-allocation refusal. Vector init records exactly the requested capacity. Core names the swap formals i and j and truncate's formal length; scalar matching is by name. An independent blind derivation is pending at publication; the Sol audit matched all six rows by hand. See the [edit-verb qualification](tests/stdlib/vector-edits/QUALIFIED.md).

Checked deque capacity reservation (S-LIBRARY-038) is qualified at Source `e828dff43`, paired D334/C346. It reuses the existing Core reserve policy; no compiler, Core or ABI change. Fifteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a ring-straddling reservation with every resident readable after the low-run move, the wrapped-addition and doubling-guard refusals with the identical ring preserved, an exact target plain rounding would miss, allocation-free no-op reservations, the zero-additional and wrapped-required edges, and initial-allocation refusal. An independent blind derivation matched every tuple and attempt count; one authoring slot-budget trim is recorded. See the [reserve qualification](tests/stdlib/deque-reserve/QUALIFIED.md).

Checked word-map clearing (S-LIBRARY-037) is qualified at Source `75ffcce30`, paired D333/C345. It reuses the existing Core drain; no compiler, Core or ABI change. Eleven focused methods, ten Reference observations and 30 native observations pass across both call modes, including ASan+UBSan. Five new histories cover clearing a small table and reusing its retained backing, clearing after a growth rehash with capacity retention, clearing an already empty map, clearing full-word boundary keys, and initial-allocation refusal - the packet's only refusal history, because the Core drain requests no allocation and the clear Err arm is unreachable for this binding. An independent blind derivation and the Sol audit both matched every tuple and attempt count. See the [clearing qualification](tests/stdlib/hashmap-clearing/QUALIFIED.md).

Checked word-map capacity management (S-LIBRARY-036) is qualified at Source `5611906b7`, paired D332/C344. It reuses the existing Core reserve and shrink frames; no compiler, Core or ABI change. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a reserve-driven rehash with retained contents and values, the exact doubling-guard refusal, shrink after growth back onto the eight-bucket floor, a denied shrink that preserves the grown table, no-op shrink requests at the live limit, and initial-allocation refusal. An independent blind derivation matched every tuple, mask and attempt count; two derivation corrections made during authoring are recorded in the freeze commit. See the [capacity qualification](tests/stdlib/hashmap-capacity/QUALIFIED.md).

Checked word-map membership and emptiness (S-LIBRARY-035) is qualified at Source `4b4ff06ac`, paired D331/C343. It reuses the retained probe and view frames; no compiler, Core or ABI change. Nine focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover the membership lifecycle from an empty map, both sides of a wrapped probe chain, allocation-free probes at full live capacity, full-word key and value boundaries, initial-allocation refusal, and membership across a growth rehash with a successor probe. Both queries are total on their single ok exit and their declared Err arms are unreachable, reusing Refused(0) like the vacuous len and capacity arms. An independent blind derivation matched every tuple, hash placement and attempt count. See the [membership qualification](tests/stdlib/hashmap-membership/QUALIFIED.md).

Word-map upsert (S-LIBRARY-034) is qualified at Source `75f53de11`, paired D330/C342. It reuses the existing retained edit frame; no compiler, Core or ABI change. Eight focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover in-place replacement with an insert-only duplicate guard, a wrapped-chain displaced replacement with removal after upsert, absent-key insertion with retained peer and capacity, full-word key/value boundaries, initial-allocation refusal, and growth refusal on a filled and on a zero-reserve map. The first frozen-candidate draft returned Unexpected on every success history and its Reference output is retained separately. See the [upsert qualification](tests/stdlib/hashmap-upsert/QUALIFIED.md).

Copied word-map removal (S-LIBRARY-033) is qualified at Source `2961679cd`, paired D329/C341. It uses the existing retained owner frame. Seven focused methods, six Reference observations and 18 native observations pass across both call modes, including ASan+UBSan. Three new histories cover a wrapped probe chain, full-width keys and allocation refusal. The first focused run exits 1 because its generated file was placed one directory too deep for its relative imports. The corrected run and retained failure have separate receipts. See the [removal qualification](tests/stdlib/hashmap-remove/QUALIFIED.md).

S-LOAN-007 adapts one explicit numeric value to a genuine retained readonly
Core refword at a private registered resident producer. A copied home and local
query reference close before BOTH Source arms; fresh output remains borrowed
only from the exact owner. Existing certificates, custody and native ABI remain.
std.hashmap.get uses this adapter behind a copied Value/Empty result. No caller
address syntax or arbitrary provider fault/purity guarantee. Paired D328/C340.

Actual five-tool build exits 0 in 192.457 seconds; 37 focused methods exit 0 (27.179 unittest / 27.729 supervised seconds). Runtime/supervisor exit 0 in 27.307 seconds: 44 commands, 20 Reference and 60 native observations, four maps and 12 retired ELF hosts. Ordinary O0/O2 completes first (36 commands, 20 Reference, 40 native, eight hosts), then separate O1 ASan+UBSan (eight commands, 20 native, four hosts). Five exact old hash-map case/output objects are reused, zero new histories. Added empty/present/missing/MAX/duplicate-value and scalar-snapshot assertions observe copied get without inventing new input/output cases. Original Source unsupported-reference refusal and malformed-header versus corrected legal/early-home-drop Core controls retain their own receipts. Genuine catalog mappings and selected typed guards do not establish arbitrary provider purity/hard-fault cleanup, general key families or a native lifetime theorem. Last successful accumulated full remains 3108; failed 3133 and its separate corrected 16-method focus remain distinct. The first focused run exits 1: two prior negative expectations named the wrong diagnostic stage. The earlier runtime report has 21 commands and no final exit; the completed run is separate.

| Material | Revision |
| --- | --- |
| Frozen reused-map packet | `b77fbc4c3b46b0d8300a7c0bd8f35c83a2d10a85` |
| Compiler implementation | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Library source | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Runtime source | `4243565258b79d4b16ada1530d02487700726494` |

All 12 owned ELF hosts retired: 1134592 allocated bytes (1099384 logical bytes) recovered. No Cargo output was created by this cohort; retain the active Lean compiler cache.

[Qualification](tests/resources/scalar-reference-residents/QUALIFIED.md) separates exact old map histories, additional lookup assertions, corrected controls and actual lifetime checks.

The latest 3133-method accumulated attempt exits 1 at source `c646dcf43d1702fcb1dca9ee153bcbd0f054c115`: one
historical count-owner expectation fails, with no errors or skips. All 9399
lifecycle events are retained. It expected a global one-owner limit where
S-ITER-005 now applies the count cap to actual count-bearing functions.
The separate test-only adoption focus passes 16 methods at
`e4542e9c9c88da690580c3e63e501ea9ff75bad9`; it does not make the failed full a pass.
Compiler tools remain `588ee8bc84df75f6cb40571649d8292e53c4c1b7`, Core library data `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`; no Cargo
output was created. Unittest/suite/supervisor times are 637.066/638.932/641.180 seconds.
The [attempt report](../docs/research/results/surface-batch-loan-returns-linux-20261118.json) preserves failed receipts and the separate
focused correction. Latest successful full evidence remains the 3108-method
batch below. A later substantive integration will receive the next full;
no full rerun is attributed to this test-only expectation adoption.

The accumulated resource/module/concurrency batch passes 3108 distinct methods,
with no failures, errors or skips at source `a1ac1f58da80f4394e5f783d95fe8a24a8216462`.
Tools remain `c5f1c6d55d20156bed1d9a04753ed6c3d0838321`; Core library data
retains `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`. All 3082 prior method IDs
remain, plus 26 new methods; 9324 exact lifecycle events cover 3108 unique IDs.
Unittest/suite/supervisor times are 548.751/550.958/552.849 seconds. No Cargo
output was created. The [batch report](../docs/research/results/surface-batch-residents-linux-20261118.json) retains receipts and ledger SHA.
This is finite accumulated behavior evidence, not a performance or native proof.

The earlier accumulated collection/ownership batch passes 3082 distinct methods,
with no failures, errors or skips at source `bfabfe282f1708a3c8ba28d4f160870780ef6b62`.
Compiler tools remain at `1e85866d26c577c99f945b7b81ad7dda46ea2899`;
Core library data is separately pinned at `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`.
All 9246 exact start/success/stop events cover unique method IDs. Unittest,
suite and supervised times are 469.453, 472.027 and 473.633 seconds.
The [batch report](../docs/research/results/surface-batch-collections-linux-20261118.json) retains the ledger SHA and receipts. No Cargo
target was created. This finite accumulated regression does not establish
performance, native refinement or database parity. The earlier 3062-method
vector-access and older library-composition reports retain their original pins.

The earlier accumulated vector-access batch passes 3062 discovered
methods with no failures, errors or skips. The inspected run exits 0 at source
`3fe3de2a4ee13e1774c32064228b594dd51d5581` with unchanged tools
`eaae8c3bead5490412b44853fe00ba85f5272f95`. Its 9186 exact lifecycle events cover 3062 unique IDs;
unittest, suite and supervised times are 695.309, 697.993 and
702.386 seconds. The [batch report](../docs/research/results/surface-batch-vector-access-linux-20261118.json) retains exact pins,
ledger SHA and receipt location. No Cargo target was created. This is finite
accumulated regression, not a native theorem, performance or database-parity result.

The earlier accumulated library-composition batch passes 3046 executions,
representing 3041 logical methods and five imported-fixture repeats, with no
failures, errors or skips. Suite and supervisor exit 0 at source
`04f625881f8bc513abef8d60d0b2f446fe211031` with unchanged tools
`6d25bb1f68620508b8f85dcde789173b8bc0b386` (667.402 supervised seconds).
Its 9138 lifecycle events and exact pins are in the [batch report](../docs/research/results/surface-batch-library-composition-linux-20261118.json).
A later test-import cleanup at `b07aaedb7` removes only duplicate discovery;
57 affected focused methods pass, and collection now finds 3041 methods.
The full was not repeated for that test-only change. No Cargo output was created.

The earlier accumulated S026-S029 batch now passes3028 discovered tests,0 failures,
errors/skips at source `074cdd394bfd6538d37af829bbd14064b521c2a7` /
tools `7a4b6cc1755fe3646e842ed2a66f4a45448c571b`: actual suite/supervisor0,
9084 exact start/success/stop events for3028 unique IDs, unchanged tools,
597.925 unittest/604.773 supervised seconds. No Cargo target created. Ledger
SHA `2b826acc1a6013eb8b6d34582e84ae6b13e4b9649f4a3bb20763cc671c319c63`.
Receipts persist in
`.research-cache/evidence/surface-batch-compound-scopes-linux-20261118-local`;
Release retention pending. This fresh full does not imply native refinement,
performance, whole-agent token gains or database parity. The earlier3016 full
keeps its original separate pins/receipts.

## Prior deliveries and broad regression

S-LIBRARY-022 strict Source forwarders remain separately qualified at their
[original pins](tests/collections/retained-forwarders/QUALIFIED.md); wrapper/alias repetitions reuse S021 cases.

S-LIBRARY-021 private retained pairs remain separately qualified at their
[original pins](tests/collections/retained-pair/QUALIFIED.md); its borrowed-actual exclusion changes only at exact S022 sites.

S033 record-payload consumers remain separately qualified at their
[original pins](tests/resources/record-payload-consumers/QUALIFIED.md); Result-record caller headers remain excluded.

S032 private closed callers remain separately qualified at their
[original pins](tests/resources/private-match-callers/QUALIFIED.md); old scalar resource callers stay unseeded.

S031 closed-copyable helper parameters remain separately qualified at their
[original pins](tests/resources/copyable-helper-parameters/QUALIFIED.md); scalar defaults and explicit value-mode guards stay.

S030 pure aggregate results (#482), published4f5246410, keeps53 focus and352
expected runtime statuses/64 Reference/128 native/56maps/16histories/two configs,
32 retired ELFs757760 allocated bytes. Numeric default result purity/diagnostics
and old true-default fixtures retain their separate pins; no new full follows.

S029 outer count-body scopes (#481), published074cdd394, keep40 focused methods
and334 expected runtime statuses/64 Reference/128 native/56maps/16 histories,
16 retired ELFs430080 allocated bytes. Its outside/header/nested/while/default
boundaries remain; no general loop permission follows.

S028 modular scopes (#480) is published959521d5f: separate linked-Err cleanup
repair, corrected23 baseline/14 repair-focus, module build/corrected37 focus,
246 expected runtime statuses/32 Reference/64 native/48maps/two actual linked
inspections/eight inherited histories,16 retired ELFs405504 allocated bytes.
S027 standalone scopes (#479) is published1b89630a3: corrected47 focus,360 expected
statuses/64 Reference/128 native/64maps/16 histories,16 retired393216 bytes.
S026 ordered ordinary duties and earlier feature guides retain their exact pins.
Peer FFmpeg history through9e60115d7 is preserved; peer performance stays separate.

The earlier full passes3016 discovered tests,0 failures/errors/skips, suite/
supervisor0 and9048 exact lifecycle events at source
`84a5c7127a78f91476884c850093f29f6ec4be35` /
tools `474f4763efe7c404e46836884e429f6ead72893e` (717.114 supervised seconds).
Ledger SHA `6d763230c32642dd4b888dd10c0880b68062f089180fa565bd103326362887ec`.
It predates S026-S029; its receipts stay separately preserved.

## Export path correction

Relative provider paths now retain their target when Core output moves to another
directory. At `6b7743067`, build, 34 focused methods and five real Source/emit/Core
checks exit 0. Catalog identity and lexical symlink spelling are preserved;
there is no new language/ABI permission. The original regression failure and
[qualified receipt](../docs/research/results/relative-provider-import-linux-20261118.json) remain separate.

The paired reader check exits 0 with 1084 reviewed paths and 28 candidate
examples. An earlier instruction-wording false positive is preserved; the
reference creation/disposal names are now spelled separately.

## Next executable work

The deque facade's admissible frontier is now fully exposed (20 forwarders plus the composed get). Remaining within Surface ownership: the bytes and search supply-profile decision posted on the coordination board (adopting --core-library dependencies for currently self-contained modules needs an ack), and beyond it the owned_hash_map mechanism slices (entry tickets, iterators, drain resources, loan-input removals, ref-returning pairs) that belong to the Core owner. No further unilateral facade slices are planned.ckpoint

Continue autonomously on shared main; no pause is active. Root Shahzad/Codex
owns tracked writes, builds and publication. Helpers use scratch only. Read
`.local/LOCAL_AGENTS.md` for the private recovery pointer. Keep private state
outside this publishable repository.

## Latest language delivery

Checked vector edit verbs (S-LIBRARY-039) are qualified at Source `9e38926c9`, paired D335/C347. They reuse the existing Core buffer operations; no compiler, Core or ABI change. Sixteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover swapping the first and third residents on an exact-fit backing with a refused out-of-range swap leaving contents unchanged, clearing and reusing the retained backing, truncating a suffix with survivors readable in order, a beyond-prefix truncate that leaves the vector unchanged, boundary index swaps on a fuller vector, and initial-allocation refusal. Vector init records exactly the requested capacity. Core names the swap formals i and j and truncate's formal length; scalar matching is by name. An independent blind derivation is pending at publication; the Sol audit matched all six rows by hand. See the [edit-verb qualification](tests/stdlib/vector-edits/QUALIFIED.md).

Checked deque capacity reservation (S-LIBRARY-038) is qualified at Source `e828dff43`, paired D334/C346. It reuses the existing Core reserve policy; no compiler, Core or ABI change. Fifteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a ring-straddling reservation with every resident readable after the low-run move, the wrapped-addition and doubling-guard refusals with the identical ring preserved, an exact target plain rounding would miss, allocation-free no-op reservations, the zero-additional and wrapped-required edges, and initial-allocation refusal. An independent blind derivation matched every tuple and attempt count; one authoring slot-budget trim is recorded. See the [reserve qualification](tests/stdlib/deque-reserve/QUALIFIED.md).

Checked word-map clearing (S-LIBRARY-037) is qualified at Source `75ffcce30`, paired D333/C345. It reuses the existing Core drain; no compiler, Core or ABI change. Eleven focused methods, ten Reference observations and 30 native observations pass across both call modes, including ASan+UBSan. Five new histories cover clearing a small table and reusing its retained backing, clearing after a growth rehash with capacity retention, clearing an already empty map, clearing full-word boundary keys, and initial-allocation refusal - the packet's only refusal history, because the Core drain requests no allocation and the clear Err arm is unreachable for this binding. An independent blind derivation and the Sol audit both matched every tuple and attempt count. See the [clearing qualification](tests/stdlib/hashmap-clearing/QUALIFIED.md).

Checked word-map capacity management (S-LIBRARY-036) is qualified at Source `5611906b7`, paired D332/C344. It reuses the existing Core reserve and shrink frames; no compiler, Core or ABI change. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a reserve-driven rehash with retained contents and values, the exact doubling-guard refusal, shrink after growth back onto the eight-bucket floor, a denied shrink that preserves the grown table, no-op shrink requests at the live limit, and initial-allocation refusal. An independent blind derivation matched every tuple, mask and attempt count; two derivation corrections made during authoring are recorded in the freeze commit. See the [capacity qualification](tests/stdlib/hashmap-capacity/QUALIFIED.md).

Checked word-map membership and emptiness (S-LIBRARY-035) is qualified at Source `4b4ff06ac`, paired D331/C343. It reuses the retained probe and view frames; no compiler, Core or ABI change. Nine focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover the membership lifecycle from an empty map, both sides of a wrapped probe chain, allocation-free probes at full live capacity, full-word key and value boundaries, initial-allocation refusal, and membership across a growth rehash with a successor probe. Both queries are total on their single ok exit and their declared Err arms are unreachable, reusing Refused(0) like the vacuous len and capacity arms. An independent blind derivation matched every tuple, hash placement and attempt count. See the [membership qualification](tests/stdlib/hashmap-membership/QUALIFIED.md).

Word-map upsert (S-LIBRARY-034) is qualified at Source `75f53de11`, paired D330/C342. It reuses the existing retained edit frame; no compiler, Core or ABI change. Eight focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover in-place replacement with an insert-only duplicate guard, a wrapped-chain displaced replacement with removal after upsert, absent-key insertion with retained peer and capacity, full-word key/value boundaries, initial-allocation refusal, and growth refusal on a filled and on a zero-reserve map. The first frozen-candidate draft returned Unexpected on every success history and its Reference output is retained separately. See the [upsert qualification](tests/stdlib/hashmap-upsert/QUALIFIED.md).

Copied word-map removal (S-LIBRARY-033) is qualified at Source `2961679cd`, paired D329/C341. It uses the existing retained owner frame. Seven focused methods, six Reference observations and 18 native observations pass across both call modes, including ASan+UBSan. Three new histories cover a wrapped probe chain, full-width keys and allocation refusal. The first focused run exits 1 because its generated file was placed one directory too deep for its relative imports. The corrected run and retained failure have separate receipts. See the [removal qualification](tests/stdlib/hashmap-remove/QUALIFIED.md).

S-LOAN-007 adapts one explicit numeric value to a genuine retained readonly
Core refword at a private registered resident producer. A copied home and local
query reference close before BOTH Source arms; fresh output remains borrowed
only from the exact owner. Existing certificates, custody and native ABI remain.
std.hashmap.get uses this adapter behind a copied Value/Empty result. No caller
address syntax or arbitrary provider fault/purity guarantee. Paired D328/C340.

Actual five-tool build exits 0 in 192.457 seconds; 37 focused methods exit 0 (27.179 unittest / 27.729 supervised seconds). Runtime/supervisor exit 0 in 27.307 seconds: 44 commands, 20 Reference and 60 native observations, four maps and 12 retired ELF hosts. Ordinary O0/O2 completes first (36 commands, 20 Reference, 40 native, eight hosts), then separate O1 ASan+UBSan (eight commands, 20 native, four hosts). Five exact old hash-map case/output objects are reused, zero new histories. Added empty/present/missing/MAX/duplicate-value and scalar-snapshot assertions observe copied get without inventing new input/output cases. Original Source unsupported-reference refusal and malformed-header versus corrected legal/early-home-drop Core controls retain their own receipts. Genuine catalog mappings and selected typed guards do not establish arbitrary provider purity/hard-fault cleanup, general key families or a native lifetime theorem. Last successful accumulated full remains 3108; failed 3133 and its separate corrected 16-method focus remain distinct. The first focused run exits 1: two prior negative expectations named the wrong diagnostic stage. The earlier runtime report has 21 commands and no final exit; the completed run is separate.

| Material | Revision |
| --- | --- |
| Frozen reused-map packet | `b77fbc4c3b46b0d8300a7c0bd8f35c83a2d10a85` |
| Compiler implementation | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Library source | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Runtime source | `4243565258b79d4b16ada1530d02487700726494` |

All 12 owned ELF hosts retired: 1134592 allocated bytes (1099384 logical bytes) recovered. No Cargo output was created by this cohort; retain the active Lean compiler cache.

[Qualification](tests/resources/scalar-reference-residents/QUALIFIED.md) separates exact old map histories, additional lookup assertions, corrected controls and actual lifetime checks.

The latest 3133-method accumulated attempt exits 1 at source `c646dcf43d1702fcb1dca9ee153bcbd0f054c115`: one
historical count-owner expectation fails, with no errors or skips. All 9399
lifecycle events are retained. It expected a global one-owner limit where
S-ITER-005 now applies the count cap to actual count-bearing functions.
The separate test-only adoption focus passes 16 methods at
`e4542e9c9c88da690580c3e63e501ea9ff75bad9`; it does not make the failed full a pass.
Compiler tools remain `588ee8bc84df75f6cb40571649d8292e53c4c1b7`, Core library data `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`; no Cargo
output was created. Unittest/suite/supervisor times are 637.066/638.932/641.180 seconds.
The [attempt report](../docs/research/results/surface-batch-loan-returns-linux-20261118.json) preserves failed receipts and the separate
focused correction. Latest successful full evidence remains the 3108-method
batch below. A later substantive integration will receive the next full;
no full rerun is attributed to this test-only expectation adoption.

The accumulated resource/module/concurrency batch passes 3108 distinct methods,
with no failures, errors or skips at source `a1ac1f58da80f4394e5f783d95fe8a24a8216462`.
Tools remain `c5f1c6d55d20156bed1d9a04753ed6c3d0838321`; Core library data
retains `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`. All 3082 prior method IDs
remain, plus 26 new methods; 9324 exact lifecycle events cover 3108 unique IDs.
Unittest/suite/supervisor times are 548.751/550.958/552.849 seconds. No Cargo
output was created. The [batch report](../docs/research/results/surface-batch-residents-linux-20261118.json) retains receipts and ledger SHA.
This is finite accumulated behavior evidence, not a performance or native proof.

The earlier accumulated collection/ownership batch passes 3082 distinct methods,
with no failures, errors or skips at source `bfabfe282f1708a3c8ba28d4f160870780ef6b62`.
Compiler tools remain at `1e85866d26c577c99f945b7b81ad7dda46ea2899`;
Core library data is separately pinned at `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`.
All 9246 exact start/success/stop events cover unique method IDs. Unittest,
suite and supervised times are 469.453, 472.027 and 473.633 seconds.
The [batch report](../docs/research/results/surface-batch-collections-linux-20261118.json) retains the ledger SHA and receipts. No Cargo
target was created. This finite accumulated regression does not establish
performance, native refinement or database parity. The earlier 3062-method
vector-access and older library-composition reports retain their original pins.

The earlier accumulated vector-access batch passes 3062 discovered
methods with no failures, errors or skips. The inspected run exits 0 at source
`3fe3de2a4ee13e1774c32064228b594dd51d5581` with unchanged tools
`eaae8c3bead5490412b44853fe00ba85f5272f95`. Its 9186 exact lifecycle events cover 3062 unique IDs;
unittest, suite and supervised times are 695.309, 697.993 and
702.386 seconds. The [batch report](../docs/research/results/surface-batch-vector-access-linux-20261118.json) retains exact pins,
ledger SHA and receipt location. No Cargo target was created. This is finite
accumulated regression, not a native theorem, performance or database-parity result.

The earlier accumulated library-composition batch passes 3046 executions,
representing 3041 logical methods and five imported-fixture repeats, with no
failures, errors or skips. Suite and supervisor exit 0 at source
`04f625881f8bc513abef8d60d0b2f446fe211031` with unchanged tools
`6d25bb1f68620508b8f85dcde789173b8bc0b386` (667.402 supervised seconds).
Its 9138 lifecycle events and exact pins are in the [batch report](../docs/research/results/surface-batch-library-composition-linux-20261118.json).
A later test-import cleanup at `b07aaedb7` removes only duplicate discovery;
57 affected focused methods pass, and collection now finds 3041 methods.
The full was not repeated for that test-only change. No Cargo output was created.

The earlier accumulated S026-S029 batch now passes3028 discovered tests,0 failures,
errors/skips at source `074cdd394bfd6538d37af829bbd14064b521c2a7` /
tools `7a4b6cc1755fe3646e842ed2a66f4a45448c571b`: actual suite/supervisor0,
9084 exact start/success/stop events for3028 unique IDs, unchanged tools,
597.925 unittest/604.773 supervised seconds. No Cargo target created. Ledger
SHA `2b826acc1a6013eb8b6d34582e84ae6b13e4b9649f4a3bb20763cc671c319c63`.
Receipts persist in
`.research-cache/evidence/surface-batch-compound-scopes-linux-20261118-local`;
Release retention pending. This fresh full does not imply native refinement,
performance, whole-agent token gains or database parity. The earlier3016 full
keeps its original separate pins/receipts.

## Prior deliveries and broad regression

S-LIBRARY-022 strict Source forwarders remain separately qualified at their
[original pins](tests/collections/retained-forwarders/QUALIFIED.md); wrapper/alias repetitions reuse S021 cases.

S-LIBRARY-021 private retained pairs remain separately qualified at their
[original pins](tests/collections/retained-pair/QUALIFIED.md); its borrowed-actual exclusion changes only at exact S022 sites.

S033 record-payload consumers remain separately qualified at their
[original pins](tests/resources/record-payload-consumers/QUALIFIED.md); Result-record caller headers remain excluded.

S032 private closed callers remain separately qualified at their
[original pins](tests/resources/private-match-callers/QUALIFIED.md); old scalar resource callers stay unseeded.

S031 closed-copyable helper parameters remain separately qualified at their
[original pins](tests/resources/copyable-helper-parameters/QUALIFIED.md); scalar defaults and explicit value-mode guards stay.

S030 pure aggregate results (#482), published4f5246410, keeps53 focus and352
expected runtime statuses/64 Reference/128 native/56maps/16histories/two configs,
32 retired ELFs757760 allocated bytes. Numeric default result purity/diagnostics
and old true-default fixtures retain their separate pins; no new full follows.

S029 outer count-body scopes (#481), published074cdd394, keep40 focused methods
and334 expected runtime statuses/64 Reference/128 native/56maps/16 histories,
16 retired ELFs430080 allocated bytes. Its outside/header/nested/while/default
boundaries remain; no general loop permission follows.

S028 modular scopes (#480) is published959521d5f: separate linked-Err cleanup
repair, corrected23 baseline/14 repair-focus, module build/corrected37 focus,
246 expected runtime statuses/32 Reference/64 native/48maps/two actual linked
inspections/eight inherited histories,16 retired ELFs405504 allocated bytes.
S027 standalone scopes (#479) is published1b89630a3: corrected47 focus,360 expected
statuses/64 Reference/128 native/64maps/16 histories,16 retired393216 bytes.
S026 ordered ordinary duties and earlier feature guides retain their exact pins.
Peer FFmpeg history through9e60115d7 is preserved; peer performance stays separate.

The earlier full passes3016 discovered tests,0 failures/errors/skips, suite/
supervisor0 and9048 exact lifecycle events at source
`84a5c7127a78f91476884c850093f29f6ec4be35` /
tools `474f4763efe7c404e46836884e429f6ead72893e` (717.114 supervised seconds).
Ledger SHA `6d763230c32642dd4b888dd10c0880b68062f089180fa565bd103326362887ec`.
It predates S026-S029; its receipts stay separately preserved.

## Export path correction

Relative provider paths now retain their target when Core output moves to another
directory. At `6b7743067`, build, 34 focused methods and five real Source/emit/Core
checks exit 0. Catalog identity and lexical symlink spelling are preserved;
there is no new language/ABI permission. The original regression failure and
[qualified receipt](../docs/research/results/relative-provider-import-linux-20261118.json) remain separate.

The paired reader check exits 0 with 1084 reviewed paths and 28 candidate
examples. An earlier instruction-wording false positive is preserved; the
reference creation/disposal names are now spelled separately.

## Next executable work

Continue the facade survey frontier within Surface ownership: the vector facade gains the remaining one-line forwarders (`swap`, `clear`, `truncate`, `is_empty`) against the existing Core vector procedures, then the bytes and search facades decide whether to adopt provider dependencies for their total query forwarders. Deque members beyond reserve (swap, remove, insert, rotate, clear, truncate and friends) follow the same shape after these.

Root owns tracked writes, builds and publication. Helpers remain scratch-only.
Use focused behavior checks while implementing and broader regression only at
stable accumulated checkpoints.

Broader resource/concurrency, traversal/host/public-owner connectors, production
compiler, held-out minimum2x whole-agent costs and database parity remain open.
