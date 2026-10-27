# Shared error-policy reuse

Sharing the policy reduces repeated source, but does not meet the minimum 2x
target. The best Surface/Core ratios for one, two and eight clients are
**0.773, 0.717 and 0.685**. Core gets the same opportunity to share ordinary
helpers; generated Core is never the denominator.

The [protocol](PROTOCOL.md) and [192 literal cases](cases.json) were frozen at
`634cbfc5` before the four source arms. Each client preserves success, primary
failure, cleanup failure or both causes in that order. Zero is a real error.
Every input domain is checked, even on branches that do not use it; traps leave
all caller outputs untouched. This pure policy does not acquire or finalize a
resource. The resource and SSH fixtures retain their separate scope.

## Execution before accounting

The [complete observations](../../../../docs/spec/results/surface-outcome-reuse.json)
are pinned to source `74a4d165` and Core tools `a83ac44d`. Clang and GCC each pass
1,152 Reference and 3,456 native observations: flat/modular Surface and handwritten
Core, both Surface call strategies, O0/O2/ASan+UBSan. All 1,152 sanitizer execution
stderr files per compiler are empty. A Core-admitted helper that swaps the two
error causes is detected by both observers. Exact evidence validation rejects
missing lanes, altered words, changed trap behavior and missing controls.

The [count report](../../../../docs/spec/results/surface-outcome-reuse-counts.json)
uses independently committed accounting code and inputs at `a34c3786`. Every
counted source matches its execution-qualified Git blob. Later inference repairs
do not relabel these earlier execution observations.

## Complete source

Both tiktoken 0.12.0 encodings, cl100k_base and o200k_base, give these counts:

| Clients | Flat Surface | Modular Surface | Flat Core | Modular Core | Best Surface / best Core |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 109 | 154 | 141 | 210 | 0.773 |
| 2 | 218 | 193 | 282 | 269 | 0.717 |
| 8 | 872 | 427 | 1,128 | 623 | 0.685 |

All unique authored files count once, including imports, domains, sum definitions
and helper bodies. Per-client cold totals and repeated uncached totals remain in
the report. Flat source wins with one client; sharing wins from two in this
corpus. The eight-client modular Surface form saves about 31% against the
strongest qualified Core control. The required 50% saving is still absent.

## Actual retrieval exchanges

These totals include eight independent compact request/response exchanges:

| Workflow | cl100k tokens | o200k tokens | Behavior available |
| --- | ---: | ---: | --- |
| Complete source and revision | 1,813 | 1,813 | All loaded source |
| Selected API | 1,339 | 1,358 | Contracts only |
| Selected body | 2,573 | 2,629 | Policy body omitted |
| Selected, then expanded policy | 5,554 | 5,658 | Both bodies, two exchanges |
| Reachable structured context | 2,981 | 3,029 | Both bodies, one exchange |
| Checked-source context | 2,477 | 2,501 | All loaded source plus validation metadata |
| Automatic format selection | 2,477 | 2,501 | Same source format selected here |

Automatic selection minimizes serialized UTF-8 bytes, not tokenizer cost. It
saves about 17% against the structured response here, yet costs 37–38% more than
plain source. Neither API-only nor selected-body replies contain the complete
policy. No cache saving or invented Core context service is assumed.

Checked-source replies reconstruct the same public API. A private policy edit
changes the source revision without changing that API; a public domain edit
changes both. Those freshness probes are not new execution qualifications.

## What this changes next

Ordinary module reuse is useful but insufficient by itself. Preserve this corpus
as a control while evaluating reusable resource contracts and composition of
several ordinary outcomes. Avoid an exponential tree of policy branches without
discarding cause identity or silently changing the existing tag/payload ABI.
Any shorter peer Core form must pass the same oracle before becoming a denominator.

Whole-agent success, teaching, reasoning, repairs, failures, actual cache behavior,
runtime performance and deployment size remain unmeasured. The common
dimension-only native observer is excluded equally from source counts. Neither
the minimum source gate nor the whole-agent gate is established.

```sh
.venv/bin/python surface/authoring/modules/outcome-reuse/count.py \
  --output /tmp/vive-outcome-reuse-counts.json
```
