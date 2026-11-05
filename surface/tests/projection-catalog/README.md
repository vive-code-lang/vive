# Private checked projection groups

Surface can reuse selected checked Core signatures while retaining explicit
Source domains and outcomes. This bounded development feature removes repeated
physical declarations; it does not infer a getter's meaning from its name.

```vive
domain Count = 0..4294967295;
sum CountRead { Err, Ok(Count) }
core {host_order_count,host_index_count}->CountRead;
```

Each private member requires exactly one retained, read-only host-record input
and one fresh success-only word output. Source supplies `CountRead` and checks
every produced Count, including discarded results. Ordinary errors and payload
traps remain distinct. The provider's complete checked host schema supplies
nominal identity and physical formals, without proving purity, count meaning or
snapshot stability. There are no public groups, aliases, wildcard selection,
incoming words, owners, loans or generic members in this slice.

## Source to native output

The parser records the member names and result type. A shared helper expands
fresh provider metadata before whole-graph host preflight or direct checking.
Normal type checking, module linking, call lowering and guard insertion then
produce ordinary Core. Core separately checks the emitted unit before Reference
execution or Rust export. The existing Rust host adapter constructs the borrowed
inputs; it remains part of the trusted boundary.

Structured context reports each derived signature as a Core binding with its
source-group origin. It creates no editable synthetic function body. Ordinary
functions or domains named `core`, and existing `= core` targets, retain their
grammar. The normative rule is [S-CATALOG-001](../../spec/SPEC.md#s-catalog-001);
the [Core companion](../../../core/spec/SPEC.md) explains why its implementation
and ABI need no change.

## Qualified finite replay

The independent [contract](CONTRACT.md), [literal histories](cases.json),
[program](program.vive) and [refusal controls](rejections.json) were frozen at
`9bdabd7ed6c9713dd8d4bb913df891afc35eacac` before implementation
`6ab7f9b03755c02a6c424d8574f4c9a0fea8d243`.

The first runtime campaign at matching Surface/Core tools
`7856338a35da40cf8fd55fe1b848b29c2759f520` passes:

| Evidence unit | Observed |
| --- | ---: |
| Frozen literal histories | 13 |
| Provider histories | 7 |
| Source contexts, each checked with full and selected API queries | 14 |
| Admitted Core units | 28 |
| Reference observations | 52 |
| Native observations, Rust O0/O3 | 104 |
| Rust builds | 56 |
| Process actors / Git guards | 373 / 1,545 |

Every literal is exercised through both the group form and the exact private
prototype control, with both requested emission styles. Histories cover zero
and one counts, the valid Count maximum, selected overflow, both nullary errors,
discarded valid and invalid results, and empty-Order short circuit before an
invalid Index getter. The maximum uses a controlled provider value, without a
huge allocation or policy loop. Original providers, host inputs and authored
answers remain pinned.

The replay checks the ordered scalar/host ABI, public API, complete nominal
schema, actual Reference/native outcomes, reported allocations and unchanged
inputs. These observations do not establish universal purity, no copying or
native correctness. The Rust toolchain, observer and host construction remain
trusted. Two requested styles are not independent compiler implementations.

An independent read-only audit compared the original literal answers with every
actual stream, rebuilt all input-only observers and checked provider closures,
ABI, artifacts, source maps, guards and retirement order. It found no finite-scope
publication blocker. Every catalog/control pair produced byte-identical Core,
Rust and observer text within its provider/style group.

All 56 executable outputs were retired after their final consumers, recovering
208,994,304 allocated bytes; none remains. The active Core Lean cache is retained
for subsequent integration work.

Read the [summary](../../../docs/research/results/surface-projection-catalog/summary.json)
and [exact compressed runtime receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-projection-catalog/runtime.json.gz).
[Three retained integrity groups](../retained_evidence/test_projection_catalog_evidence.py)
pass normal and optimized Python, including changed-answer, missing-guard and
late-retirement controls. They validate evidence; they do not rerun native code.

## Separate controls and open gates

Fourteen focused helper/Source groups pass normal and optimized Python, and the
full Python suite passes 1,551 tests at the feature checkpoint. Tests include
21 frozen Source refusals, five admissions, two legacy parser controls and
17 synthetic metadata refusals. Synthetic malformed metadata is a consumer test,
not evidence that Core admits those declarations.

An actual [26-check Source receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-projection-catalog/source-checks.json.gz)
also passes at matching feature source/Core tools `6ab7f9b03`. This development
receipt has no full per-actor committed-source protection, Reference/native run
or editor-freshness claim. It stays separate from the guarded runtime campaign.

The two frozen public-tool histories now pass at Source `a329020d1` and actual
Core build `e69828444`: 21 actors / 125 guards, four provider admissions/four
checked snapshots, two Source checks/four APIs, three inspections, one stale-edit
refusal and one whole-graph refusal. The exact provider comment changes the
provider and combined edit revisions while the API remains unchanged. Applying
the old revision returns `E_STALE`; Source bytes, modes and file inventory remain
unchanged. An unreachable imported resource yields `S_VIEW` in checking and
inspection. No provider procedure, Reference or native code executes. An
independent read-only audit recomputed the edit identities and inspected every
raw stream, guard and physical file; it found no finite-scope blocker.

The [exact tools receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-projection-catalog/tools.json.gz)
and [three retained integrity groups](../retained_evidence/test_projection_catalog_tools_evidence.py)
keep this cohort separate; nine synthetic receiver groups and all three retained
groups pass normal and optimized Python. Original canonical path components are
retained solely to recompute the existing Git-blob edit revisions; normalized
labels are not anonymization. Broader edit/context-origin qualification remains
open. Admission-only narrower-domain, Bool and imported-wrapper controls do not
add native observations to the table. Getter call traces, broader binding shapes,
generated field accessors, complete source costs and failure-inclusive whole-agent
costs remain open.

The [fresh joint control and source costs](accounting/README.md) now qualify
the informed handwritten Core dispatcher and all ten additional boundary
histories frozen at `ad03ecaa8`. At Source `eff5a75c2` / actual Core `22e66a487`,
the group/explicit forms in both styles plus manual Core pass 115 Reference/230
native observations (585 actors/2,398 guards). All eighty executable outputs
were retired. These histories overlap the first replay; do not sum case counts
as distinct tasks. Independent raw review found no finite-scope blocker.

After all three exact receipts were bound, the counter at `69e0ffde0` measured
group Source 157/159 root tokens and 1,093/1,096 with P/H, versus compact Core
251/252 and 1,187/1,189. Pairs are cl100k/o200k. Independent recount agrees.
The group saves only 9/11 tokens against exact prototypes; both comparisons
remain below 2×. Broader editor/context, real reuse and whole-agent gates stay
open. The [exact counts](../../../docs/research/results/surface-projection-catalog/source-counts.json)
keep all five actual files and excluded costs explicit.

The [predecessor complete token scope](../host-ordering/algorithm/ablation/README.md)
is still negative: compact A3 costs 1,541/1,558 tokens versus Core's
1,466/1,471. That is a different job from this two-getter diagnostic. The new
counts establish no aggregate efficiency, timing or binary-size result.
Charge every actual declaration, provider, host, import and setup file before
claiming a gain, and permit equally compact Core factoring.

## Reproduce

Build the actual Core tools from the intended clean source revision first.
Use its full Git revision for `--core-tools-built-from`; it is an observed build
provenance value, not a label to change when a check fails.

```sh
.venv/bin/python surface/tests/projection-catalog/runtime.py \
  --artifacts .local/object-model-research/projection-catalog-runtime-fresh \
  --lake /absolute/path/to/the/pinned/lake \
  --core-tools-built-from FULL_ACTUAL_BUILD_REVISION
.venv/bin/python -m unittest surface.tests.retained_evidence.test_projection_catalog_evidence
```

The receiver requires a new owned artifact directory, exact frozen inputs and
clean guarded dependencies. It preserves partial failures and refuses altered
answers or provenance. Do not change HEAD or guarded execution inputs during a
campaign. [Research direction](../../../docs/research/checked-projection-catalogs.md)
and [Surface plan](../../PLAN.md) keep subsequent scope separate.
