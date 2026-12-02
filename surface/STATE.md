# Surface recovery checkpoint

Continue autonomously on shared main; no pause is active. Root Shahzad/Codex
owns tracked writes, builds and publication. Helpers use scratch only. Read
`.local/LOCAL_AGENTS.md` for the private recovery pointer. Keep private state
outside this publishable repository.

## Paired edition D343/C355

The [typed CPU profile](../docs/spec/CPU.md) adds checked export promises,
shared worker loans, destinations, resource policies and optional deadlock
checking. The [KV service](../examples/durable-kv/README.md) and
[task group](../core/std/sync.md) exercise the rules. Use the [proof
report](../core/design/checked-declarations.md#check-proof-coverage) to
inspect individual entries and their limits.

## Earlier facade delivery

The facade frontier reopened and closed again at a larger surface: the joint
delivery plan (docs/surface-core-plan.md) guides the current phase. New since
S-LIBRARY-044 (all qualified with frozen Reference rows and, where noted,
native evidence):

- **Drain family (deque)**: qualified (02ac8e5d8), six histories, twelve
  Reference observations, native replay at O0/O2 in both call modes with
  clean ASan+UBSan (cc82ed483). The Core destructive closer
  `deque_drain.discard` is the family's finalizer.
- **Into-iterator family (deque)**: exposed (7c9ec2a67) and qualified
  (18710c152), five histories, ten Reference observations, native replay
  (cc82ed483). The provider pin moved to deque_into_iter.vive.
- **Hashmap drain and into families**: exposed (b8d1e353b) over the landed
  Core closers `map_drain_discard`/`map_into_discard` (c63083b4f). Each
  frozen packet (334111859) passes its six Reference and eighteen native
  observations, including both call modes and ASan+UBSan. A
  [private pair replay](tests/stdlib/hashmap-pair/QUALIFIED.md) passes 14
  Reference and 42 native observations for drain_next and into_next. It
  exercises each stored key/value pair across a wrapped collision chain,
  repeated exhaustion, early release and allocation refusal. Public
  exposure requires the application selection and joint contract review.
- **std.hashset**: new ten-member facade over owned_hash_set (aee6faa2a)
  with an example program (f6cde2486). The [hash collection replay](tests/stdlib/HASH-NATIVE.md)
  verifies its frozen histories and allocation refusal ladder through twenty
  Reference and sixty native observations.
- **Vector dedup/resize**: exposed (51cceee8d) after vector_transfer's
  import closure gained dedup.vive + sequence_resize.vive.
- **Deque resize**: exposed (a229f0285).
- **Readonly task capture admission**: checks both workers against one exact
  incoming readonly formal. The
  [replay](tests/concurrency/readonly-byte-workers/STATUS.md#readonly-root-admission-replay-2026-11-24)
  exercises readonly Bytes, readonly Words and disjoint mutable Bytes
  in both call modes with 48 Reference and 112 native observations.
- **Anchored-iterator transport (Sol-approved design, complete)**: the
  lexical Iter role is implemented end to end — data structures, provider
  binding, carrier routing, lexical operation checks, copied-word element
  lowering, public syntax, admission wiring (52b2784c4, 96af1a342,
  1522e1136, ee243a230, 90110e920, 47f5e9cc1) — and the deque facade
  exposes iter/range/iter_len/iter_next/iter_next_back (efea6f1fc). The
  qualification packet freezes six histories with 12 Reference
  observations (ba93a172c); the guide records the lexical protocol and
  the static refusal diagnostics (escape, conflicting access, incorrect
  loan origin, post-arm use, return inside the arm). The typed std.map
  comparison (surface/design/pair-yield-transport.md) satisfies the joint
  plan's review requirement: typed map serves the demonstrated pair need,
  and the word-hashmap pair-yield transport is drafted for joint review.
  The upstream carrier-consistency guard (337f68381) is verified. The
  [native replay](tests/stdlib/deque-iter/NATIVE.md) adds both call modes at
  O0, O2 and O1 with ASan+UBSan. The same early-close history checks a moving
  resize and its refusal, with exact allocation and release observations.
  The shared runner and four focused admission methods passed at `e415315d9`.

Facade count: hashmap 23, deque 38, vector 25, bytes 4, search 4, utf8 2,
hashset 10 - 106 operations across seven libraries, plus example programs
for six. Full component regression at `f642ddc82` passed 2,533 tests, exit 0.

Provider-backed search queries (S-LIBRARY-044) are qualified at Source `9d75688d7`, paired D340/C352, through the wordProviderLeafDAG profile extending S-MODULE-011 (Sol-directed; search deferral lifted). The search facade gains lower, upper, find and bounds over readonly word spans through private named-sum prototypes; all three Core procedures are single-exit total queries and find's Err carries the insertion index. Forty-four focused methods, ninety-two word-span Reference observations and 184 native observations pass, with allocations zero and canary backing intact; all 46 rows reuse frozen indices (16 originals pinned c269f2a13 + 8 windows) with no new numerical holdouts. BREAKING supply change: checking any std.search importer requires the search provider. The hand-written Source binary search is retained at its frozen revision as the packet control; no sortedness proof, performance or parity claim follows. Every facade in surface/std is now either fully exposed or explicitly deferred with a recorded decision. See the [search qualification](tests/stdlib/search-provider/QUALIFIED.md).


## Prior deliveries

Earlier slice deliveries and their retained evidence, newest first. The current
checkpoint is the section above.


### S-LIBRARY-043 (D339/C351): checked hashmap entry procedures

Checked hashmap entry procedures (S-LIBRARY-043) are qualified at Source `376eccd5a`, paired D339/C351, through the Sol-directed flat-outcome ruling and the wordViews reference adapter (7cf279a1c, edit-owner requirement 376eccd5a). remove_entry and take_entry return the stored key and value through the flat Removal named outcome; remove_entry adapts one copied scalar onto one loan-free retained ref<word> formal with the copy-then-borrow closing on both edges; take_entry binds through the plain word path. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six histories cover displaced wrapped-chain residents, missing-key refusals with the map unchanged, full-word boundary take_entry pairs with distinct key and value words, reinsertion, a mixed composition over the backshifted chain, and initialization refusal. Neither procedure allocates. An independent blind audit matched all six rows and the backshift arithmetic. See the [entry-procedure qualification](tests/stdlib/hashmap-remove-entry/QUALIFIED.md).


### S-LIBRARY-042 (D338/C350): provider-backed bytes comparison

Provider-backed bytes comparison (S-LIBRARY-042) is qualified at Source `534a7da56`, paired D338/C350, through the S-MODULE-010 provider-leaf extension landed at `1588fa3ff`. The bytes facade gains equal and compare via private named-sum prototypes (the std.utf8 pattern); both Core procedures are single-exit total queries and the nullary Err arms are unreachable. Twenty-nine focused methods, twelve byte-tape Reference observations and 24 native observations pass, with allocations zero and canary backing intact. Six histories cover identical fills, a differing prefix, length-ordering with a shared prefix, an empty pair, and both unsigned boundary directions. BREAKING supply change: checking any std.bytes importer now requires the byte-order provider, admitted through the new graph profile. An independent blind derivation matched all six rows and the final byte arrays; the Sol audit reproduced the rows and demonstrated the original graph narrowing that the profile resolves. Search stays deferred by decision (its Words provider-graph profile needs separate review). See the [comparison qualification](tests/stdlib/bytes-comparison/QUALIFIED.md).


### Broad component regression at the closed facade frontier

Broad component regression at the closed facade frontier: 2,557 discovered tests, one failure - the process-group interrupt test, which passes standalone and races only under the parallel batch runner (pre-existing runner interaction, unrelated to the facade slices). All facade, binder and packet suites exit 0; the stale byte-equality and pre-addition API-set expectations exposed by the additive facade growth are now frozen-API comparisons (f1ced9cdc, 20c15c71b).


### S-LIBRARY-041 (D337/C349): checked deque remainder verbs

Checked deque remainder verbs (S-LIBRARY-041) are qualified at Source `406528072`, paired D337/C349. They reuse the existing Core ring operations; no compiler, Core or ABI change. Seventeen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover full wrapped-ring rotations in both directions through the head-only path with the zero-count and count-equals-length boundary no-ops and over-length refusals, swap_remove_front and swap_remove_back through the wrap with displaced values, an index-equals-length boundary refusal and surviving-order readbacks, make_contiguous with its no-op paths, suffix truncation with a beyond-end no-op, clearing and reusing the retained backing, and initial-allocation refusal. The clear Err arm is unreachable for this checked word binding. Every facade in surface/std is now either fully exposed or explicitly deferred with a recorded decision. Remaining Core-transport questions (nested named-sum Result payloads beyond the entry procedures, anchored iterators, drain resources) are recorded as Jeff's-team design work. Surface continues with reviews, cross-slice audits and coordination.

The S-LIBRARY-043 landing's copy of this checkpoint additionally recorded: The bytes facade supply adoption landed under the byteProviderLeafDAG profile (S-MODULE-010 extension). Remaining within Surface ownership: the search facade stays deferred by decision (its Words provider-graph profile needs separate review per the Sol ruling), and the owned_hash_map entry procedures need the outcome-shape decision posted on the board (named-sum Result payloads vs package migration) before the wordViews binder work can land. Both gates are with Jeff's team; no further unilateral surface slices are planned.


### S-LIBRARY-039 (D335/C347): checked vector edit verbs

Checked vector edit verbs (S-LIBRARY-039) are qualified at Source `9e38926c9`, paired D335/C347. They reuse the existing Core buffer operations; no compiler, Core or ABI change. Sixteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover swapping the first and third residents on an exact-fit backing with a refused out-of-range swap leaving contents unchanged, clearing and reusing the retained backing, truncating a suffix with survivors readable in order, a beyond-prefix truncate that leaves the vector unchanged, boundary index swaps on a fuller vector, and initial-allocation refusal. Vector init records exactly the requested capacity. Core names the swap formals i and j and truncate's formal length; scalar matching is by name. An independent blind derivation is pending at publication; the Sol audit matched all six rows by hand. See the [edit-verb qualification](tests/stdlib/vector-edits/QUALIFIED.md).


### S-LIBRARY-038 (D334/C346): checked deque capacity reservation

Checked deque capacity reservation (S-LIBRARY-038) is qualified at Source `e828dff43`, paired D334/C346. It reuses the existing Core reserve policy; no compiler, Core or ABI change. Fifteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a ring-straddling reservation with every resident readable after the low-run move, the wrapped-addition and doubling-guard refusals with the identical ring preserved, an exact target plain rounding would miss, allocation-free no-op reservations, the zero-additional and wrapped-required edges, and initial-allocation refusal. An independent blind derivation matched every tuple and attempt count; one authoring slot-budget trim is recorded. See the [reserve qualification](tests/stdlib/deque-reserve/QUALIFIED.md).


### S-LIBRARY-037 (D333/C345): checked word-map clearing

Checked word-map clearing (S-LIBRARY-037) is qualified at Source `75ffcce30`, paired D333/C345. It reuses the existing Core drain; no compiler, Core or ABI change. Eleven focused methods, ten Reference observations and 30 native observations pass across both call modes, including ASan+UBSan. Five new histories cover clearing a small table and reusing its retained backing, clearing after a growth rehash with capacity retention, clearing an already empty map, clearing full-word boundary keys, and initial-allocation refusal - the packet's only refusal history, because the Core drain requests no allocation and the clear Err arm is unreachable for this binding. An independent blind derivation and the Sol audit both matched every tuple and attempt count. See the [clearing qualification](tests/stdlib/hashmap-clearing/QUALIFIED.md).


### S-LIBRARY-036 (D332/C344): checked word-map capacity management

Checked word-map capacity management (S-LIBRARY-036) is qualified at Source `5611906b7`, paired D332/C344. It reuses the existing Core reserve and shrink frames; no compiler, Core or ABI change. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a reserve-driven rehash with retained contents and values, the exact doubling-guard refusal, shrink after growth back onto the eight-bucket floor, a denied shrink that preserves the grown table, no-op shrink requests at the live limit, and initial-allocation refusal. An independent blind derivation matched every tuple, mask and attempt count; two derivation corrections made during authoring are recorded in the freeze commit. See the [capacity qualification](tests/stdlib/hashmap-capacity/QUALIFIED.md).


### S-LIBRARY-035 (D331/C343): checked word-map membership and emptiness

Checked word-map membership and emptiness (S-LIBRARY-035) is qualified at Source `4b4ff06ac`, paired D331/C343. It reuses the retained probe and view frames; no compiler, Core or ABI change. Nine focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover the membership lifecycle from an empty map, both sides of a wrapped probe chain, allocation-free probes at full live capacity, full-word key and value boundaries, initial-allocation refusal, and membership across a growth rehash with a successor probe. Both queries are total on their single ok exit and their declared Err arms are unreachable, reusing Refused(0) like the vacuous len and capacity arms. An independent blind derivation matched every tuple, hash placement and attempt count. See the [membership qualification](tests/stdlib/hashmap-membership/QUALIFIED.md).


### S-LIBRARY-034 (D330/C342): word-map upsert

Word-map upsert (S-LIBRARY-034) is qualified at Source `75f53de11`, paired D330/C342. It reuses the existing retained edit frame; no compiler, Core or ABI change. Eight focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover in-place replacement with an insert-only duplicate guard, a wrapped-chain displaced replacement with removal after upsert, absent-key insertion with retained peer and capacity, full-word key/value boundaries, initial-allocation refusal, and growth refusal on a filled and on a zero-reserve map. The first frozen-candidate draft returned Unexpected on every success history and its Reference output is retained separately. See the [upsert qualification](tests/stdlib/hashmap-upsert/QUALIFIED.md).


### S-LIBRARY-033 (D329/C341): copied word-map removal

Copied word-map removal (S-LIBRARY-033) is qualified at Source `2961679cd`, paired D329/C341. It uses the existing retained owner frame. Seven focused methods, six Reference observations and 18 native observations pass across both call modes, including ASan+UBSan. Three new histories cover a wrapped probe chain, full-width keys and allocation refusal. The first focused run exits 1 because its generated file was placed one directory too deep for its relative imports. The corrected run and retained failure have separate receipts. See the [removal qualification](tests/stdlib/hashmap-remove/QUALIFIED.md).


### S-LOAN-007 (D328/C340): scalar resident readonly reference adapter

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


### Accumulated batch regressions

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


### Superseded next-work note (completed by S-LIBRARY-039 through S-LIBRARY-044)

Continue the facade survey frontier within Surface ownership: the vector facade gains the remaining one-line forwarders (`swap`, `clear`, `truncate`, `is_empty`) against the existing Core vector procedures, then the bytes and search facades decide whether to adopt provider dependencies for their total query forwarders. Deque members beyond reserve (swap, remove, insert, rotate, clear, truncate and friends) follow the same shape after these.

### Earlier slices and broad regression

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

Use the [joint plan](../docs/surface-core-plan.md) to select the next public
slice. The bounded deque drain and iterator families above are delivered.
The privately qualified word-hashmap pair yield, nested named-sum results
and broader ownership or iterator transport still require a concrete client
and the corresponding Core review. The public traversal Plan selector needs
its own joint admission decision. [Signed replay maintenance](../HANDOVER.md#7-first-action-and-roadmap)
is ready for matched current tools; archived-C results do not replace that gate.

Root owns tracked writes, builds and publication. Helpers remain scratch-only.
Use focused behavior checks while implementing and broader regression only at
stable accumulated checkpoints.

Broader resource/concurrency, traversal/host/public-owner connectors, production
compiler, held-out minimum2x whole-agent costs and database parity remain open.
