# Direct-field ordering policy

Run `direct` in [ordering.vive](../ordering.vive) with the
[current replay commands](../README.md#run-the-policy).

## Original qualification

The following measurements describe the compiler and inputs at the cited
revisions.

The [21-line candidate](candidate.vive) expresses the ordering policy through
checked host lengths/indexed fields/text comparison/Bool/count loops, without
Core getter prototypes. It preserves module `host_algorithm` and the original
public `Reply { Err(Code), Ok(Code) }` contract. This is composition of delivered
features, not a new grammar or compiler change.

### Frozen behavior and actual replay

[Contract/Source](CONTRACT.md) `fa3af7ef2` and [case mapping](CASES.json)
`e640f6cb2` precede execution. All36 original `4dcb3af2d` IDs, input objects,
status/code values and order are reused exactly. New independent histories:0.
The old Source policy and CoreA control are pinned unchanged. CoreA already has
tag/payload outputs; no wrapper or extra error normalization was added.

| Treatment | Reference | Safe native |
| --- | ---: | ---: |
| CoreA, unchanged | 36 | 72 |
| Existing accessor Source, inline/shared | 72 | 144 |
| Direct-field Source, inline/shared | 72 | 144 |
| Total observations | 180 | 360 |

Ten serial O0/O3 builds pass. Every observation matches the literal Reply tag1
and original code, UTF-8 input regions, zero modeled allocations and original
input snapshots. Candidate/old Source selected APIs match exactly: module,
Code/Reply, access modes, host closure and fingerprint. Both emission requests
are qualified; they are not additional independently authored algorithms.

The existing original-object observer returns safe `Option<(u64,u64)>`. Fresh
binding review confirms two host inputs and success tag/payload fields f2/f3.
No raw-carrier route or callback-count claim is added. The first ABI guard failed
on whitespace in that tuple spelling, before native builds; original producer/
report remain retained. Only the guard's reviewed spelling changed.

The maintained [runtime helper](runtime.py) has required Lake/output paths; its
post-qualification edit changes portability only. Exact producers, first failure,
generated inputs/Core/C/Rust, outputs and reports are in the
[verified release packet](EVIDENCE-20261112.md). All20 owned outputs were retired:38,067,336 summed logical
bytes; allocated blocks were not measured. No Cargo cache/new Core build was
created. Shared Core Lean outputs remain for active consumers.

### Exact source-count diagnostic

[Recorded counts](results/source-counts.json) and [counter](source_counts.py) pin
all UTF-8 inputs and tiktoken0.12.0. Each file is tokenized separately.

| Authored scope | cl100k_base | o200k_base |
| --- | ---: | ---: |
| New policy | 204 | 206 |
| Old Source policy | 529 | 538 |
| CoreA primary prefix, diagnostic | 423 | 427 |
| New policy +full provider/host | 1,140 | 1,143 |
| CoreA prefix +same common files, diagnostic | 1,359 | 1,364 |

The primary prefix is the exact frozen import/comment/first whole procedure; it
has not been separately qualified as a standalone file. Its approximately2.07×
component ratio is a diagnostic, not the strongest-Core or minimum-gate result.
The complete Core file has an additional entry, so its1,466/1,471 loaded totals
are unequal scopes and have no primary-policy ratio. The common936/937 tokens
are charged once to both treatments; the prefix-plus-common diagnostic is only
about1.19×. Generated Core is never the authored baseline. Preserve earlier
negative accounting; do not hide setup or multiply repeated clients to win.
Teaching/context/tools/repairs/failures, actual model cost, runtime speed and
complete deployment size remain unmeasured.

### Limits and next step

This replay covers stable immutable-member versions of the original36 only.
Repeated Source paths can add callbacks relative to Core prefetched slices;
direct get/domain traps do not implement the old getter ordinary Err0 or lying-
provider controls. Those older histories remain separate and unchanged. Count
is still0..u32MAX; full-word/application/error parity is not established.

Next assess explicit lexical view capture for deliberate retained reads and
checked block/loop/trap cleanup, then qualify its independent lifecycle cases.
No capture syntax is implemented here. Broad traversal, full ordering replacement,
native refinement and minimum2× whole-agent cost gates remain open under #74/#76.
