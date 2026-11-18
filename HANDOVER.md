# Vive recovery checkpoint

Continue autonomously on shared main; no pause is active. Root Shahzad/Codex
owns tracked writes, builds and publication. Helpers use scratch only. Read
`.local/LOCAL_AGENTS.md` for the private recovery pointer. Keep private state
outside this publishable repository.

## Latest language delivery

S-LIBRARY-027 adds ordinary Source std.vector.find and Search with Found(Count),
Missing and ReadRefused. Existing len/get and while/statement matches implement
first-match search while retaining the caller's owner and readonly authority,
without allocation or changes to contents/capacity. No Core, compiler, grammar,
ABI, provider or capability changes; paired specifications are draft311/contract323.

Index starts at zero and increments only under index<length, which bounds the
increment within Count. This is arithmetic reasoning, not a new compiler theorem.
The ordinary while path is reused; the count-loop resource gate is unchanged.

| Pin | Revision |
| --- | --- |
| Frozen search packet | `abcf16edc1f704f9db7aaec280b190b77964fd9d` |
| Source library helper | `e819ab568497f889a50103bf5b1092a1425192a6` |
| Compiler tools, unchanged | `eaae8c3bead5490412b44853fe00ba85f5272f95` |
| Qualification source | `3ff689ea54da982e688a8f6171f35e7dfc0a1b8b` |

All 47 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 16 Reference and 32 native observations, two maps, inline/shared O0/O2. Eight independent histories cover empty/spare, first/last, duplicate-first, absence, an actual stored/searched/returned UINT64_MAX word, and later mutation after early return. Pre/post lengths and Source-validated pop order are preserved; actual raw outputs, allocation/free callbacks and zero live blocks match literal expectations. The existing C observer is unchanged. Search ReadRefused remains unexecuted with these normal checked providers. No compiler/Core/ABI change or rebuild, maximum-extent/exhaustion, sanitizer/full-suite, size/performance/token or theorem claim follows; the separate accumulated regression below follows this cohort.

All four owned ELF hosts retired, recovering 98304 allocated bytes (83992 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing work.

Ordinary Source search over existing len/get/while; no Core/compiler/grammar/ABI/provider/capability changes. ReadRefused remains unexecuted under normal checked providers. Full-word finite key is not MAX extent/allocation exhaustion. No escaping/generic/owning borrow/native owner ABI/performance/theorem claim.

[Search qualification](surface/tests/stdlib/vector-find/QUALIFIED.md) records eight literal histories, exact gates and ReadRefused noncoverage.
Earlier [indexed reads](surface/tests/stdlib/vector-get/QUALIFIED.md),
[capacity](surface/tests/stdlib/vector-capacity/QUALIFIED.md),
[length](surface/tests/stdlib/vector-views/QUALIFIED.md),
[split](surface/tests/stdlib/vector/QUALIFIED.md) and
[shrink](surface/tests/stdlib/vector-shrink/QUALIFIED.md) retain separate pins.

The latest accumulated vector-access batch passes 3062 discovered
methods with no failures, errors or skips. The inspected run exits 0 at source
`3fe3de2a4ee13e1774c32064228b594dd51d5581` with unchanged tools
`eaae8c3bead5490412b44853fe00ba85f5272f95`. Its 9186 exact lifecycle events cover 3062 unique IDs;
unittest, suite and supervised times are 695.309, 697.993 and
702.386 seconds. The [batch report](docs/research/results/surface-batch-vector-access-linux-20261118.json) retains exact pins,
ledger SHA and receipt location. No Cargo target was created. This is finite
accumulated regression, not a native theorem, performance or database-parity result.

The earlier accumulated library-composition batch passes 3046 executions,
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

Prepare the next three ordinary std.vector Source aliases for indexed insert, remove and swap_remove against the actual checked Core signatures. They remain proposals until independently frozen controls/cases, Source/Core admission and finite Reference/native qualification; do not infer a new borrowing or native owner ABI permission.

Keep small cohesive commits and independent expectations. Root owns tracked
writes, builds, publication and coordination; helpers remain scratch-only.

Broader resource/concurrency, traversal/host/public-owner connectors, production
compiler, held-out minimum2x whole-agent costs and database parity remain open.
