# Vive recovery checkpoint

Continue autonomously on shared main; no pause is active. Root Shahzad/Codex
owns tracked writes, builds and publication. Helpers use scratch only. Read
`.local/LOCAL_AGENTS.md` for the private recovery pointer. Keep private state
outside this publishable repository.

## Latest language delivery

S-LIBRARY-025 (#492) adds std.vector.capacity and a tiny Core library accessor
using the existing immutable capacity operation. The result counts element slots,
independently of live length. The S024 view adapter, readonly authority, original
owner custody and both-exit temporary drop remain unchanged. This changes library
and Source binding source, not compiler tools, Core rules/IR or native ABI.
Paired specifications are draft309 / contract321.

| Pin | Revision |
| --- | --- |
| Frozen capacity packet | `3f2b77dde9818b015dfce3dbc9cbb327b48be2d6` |
| New Core library source | `a46dfea6b493e773c1371fc6b78b68855008a27d` |
| Source binding | `a46dfea6b493e773c1371fc6b78b68855008a27d` |
| Compiler tools, unchanged | `4cd3c5fa3d1a37a42e592ef036f5a1ff9e6a367d` |
| Qualification source | `17d9ad474b9b2fdbdc2f4a04902d39ad73fcff9f` |

All 41 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: 18 commands, 12 Reference and 24 native observations, two maps, inline/shared O0/O2. Six independent histories check empty capacities0/4, exact reserve growth1->5, retained spare4, live-element shrink floor5->2 and refused contraction retaining5 with contents intact. Source ChangeRefused publishes the actual mutation Err. Actual capacity queries add no allocation; observed raw outputs, request sizes, completed free callbacks and zero live blocks match literal expectations. The capacity getter always succeeds, so its runtime ordinary Err remains unexecuted. New contraction-aware observer preserves earlier observers; compiler binaries are unchanged. No full-suite rerun, sanitizer, indexing/escaping borrow/native owner ABI, size/performance/token/native theorem claim follows.

All four owned ELF hosts retired, recovering 90112 allocated bytes (76192 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

Capacity uses the unchanged S024 single-owner retained-reference adapter; both ordinary exits drop its temporary before guards/cleanup. New Core library/Source binding source, unchanged compiler tools/checker/IR/ABI. No general indexing, stored/escaping borrow, generic/owning elements, native owner entry, full allocation/exhaustion or performance/theorem claim.

[Capacity qualification](surface/tests/stdlib/vector-capacity/QUALIFIED.md) records the new six-history scope and actual gates.
Earlier [resource-view/length](surface/tests/stdlib/vector-views/QUALIFIED.md),
[split](surface/tests/stdlib/vector/QUALIFIED.md) and
[shrink](surface/tests/stdlib/vector-shrink/QUALIFIED.md) evidence retains its own pins.

The latest accumulated library-composition batch passes 3046 executions,
representing 3041 logical methods and five imported-fixture repeats, with no
failures, errors or skips. Suite and supervisor exit 0 at source
`04f625881f8bc513abef8d60d0b2f446fe211031` with unchanged tools
`6d25bb1f68620508b8f85dcde789173b8bc0b386` (667.402 supervised seconds).
Its 9138 lifecycle events and exact pins are in the [batch report](docs/research/results/surface-batch-library-composition-linux-20261118.json).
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
[original pins](surface/tests/collections/retained-forwarders/QUALIFIED.md); wrapper/alias repetitions reuse S021 cases.

S-LIBRARY-021 private retained pairs remain separately qualified at their
[original pins](surface/tests/collections/retained-pair/QUALIFIED.md); its borrowed-actual exclusion changes only at exact S022 sites.

S033 record-payload consumers remain separately qualified at their
[original pins](surface/tests/resources/record-payload-consumers/QUALIFIED.md); Result-record caller headers remain excluded.

S032 private closed callers remain separately qualified at their
[original pins](surface/tests/resources/private-match-callers/QUALIFIED.md); old scalar resource callers stay unseeded.

S031 closed-copyable helper parameters remain separately qualified at their
[original pins](surface/tests/resources/copyable-helper-parameters/QUALIFIED.md); scalar defaults and explicit value-mode guards stay.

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
[qualified receipt](docs/research/results/relative-provider-import-linux-20261118.json) remain separate.

## Next executable work

Add nonescaping indexed word reads: exactly one immutable resource view plus checked scalar value inputs, using a word-only Core helper that drops its element reference before returning a copy. Preserve empty/end/MAX-index refusal, original owner custody, later mutation and snapshot behavior; general escaping/owning-element borrows remain separate.

Keep small cohesive commits and independent expectations. Root owns tracked
writes, builds, publication and coordination; helpers remain scratch-only.

Broader resource/concurrency, traversal/host/public-owner connectors, production
compiler, held-out minimum2x whole-agent costs and database parity remain open.
