# Resume Surface development

Continue autonomously on main; no owner pause. Root integrates small Conventional
Commits, preserves teammate history and verifies every push notice. Read the
root/Surface AGENTS.md, local instructions, [PLAN](PLAN.md) and [PROGRESS](PROGRESS.json).

## Current implementation

Surface now composes one scoped scalar child with foreground work, pure scalar
setup, post-join control flow and scalar-payload Result workers. Existing exact-error
propagation works inside pure workers. Root-public and imported helpers use the
same actual-body/type/effect checks; public visibility grants no thread authority.
Captures are distinct snapshots and all result cells follow checked Core occupancy.
Launch refusal, application errors and joined traps retain their selected policies.

| Slice | Implementation / runtime | Qualification |
| --- | --- | --- |
| Explicit spawn authority and joined scalar child | 9ab86d868 / 9467424a4 | [18Reference/40native per GCC/Clang, same corpus](tests/concurrency/scalar-pair/QUALIFIED.json) |
| Scalar control after join | 46b1b55f7 / 61a25ae6d | [16Reference/36native](tests/concurrency/joined-control/QUALIFIED.json) |
| Pure setup before terminal scope | 03111068c / f6775c9fb | [12Reference/32native, launch precedence](tests/concurrency/scalar-prelude/QUALIFIED.json) |
| Scalar-payload Result workers | 2cc34366f | [16Reference/36native](tests/concurrency/result-workers/QUALIFIED.json) |
| Pure helper error propagation | 29a98b7eb / 3d1f729a4 | [22Reference/48native, eight reused plus three post-model histories](tests/concurrency/result-propagation/QUALIFIED.json) |
| Public and imported worker bodies | 3f657930e / e240aa176 | [44Reference/96native across eleven reused histories](tests/concurrency/public-workers/QUALIFIED.json) |
| Serial byte traversal composition | 2c32ee788 | [16Reference/32pointer/32value](tests/libraries/scoped-byte-traversal/QUALIFIED.json) |

All call modes/interfaces repeat their declared histories; do not add observations
as new cases. Mixed scalar/Result widths now also have [separate peer native evidence](tests/concurrency/result-workers/STATUS.md#mixed-width-workers); Root repeated24Reference/56native with cc atdf9c82e62, exit0. This is a reused cohort, not new histories.
Generic traversal Plan binding, owning/other-view task captures, nested independent launches,
async cancellation and broad resource protocols remain open.

## Full regression and correction

Latest full discovery at20998ceb0 passes2820 tests/478.065s, actual test exit0
and detached completion record0 with unchanged HEAD. It includes imported effect
bounds, joined-tail propagation and both record worker slices. The
[verified retained record group](../docs/research/results/task-record-values-linux.json)
keeps this completed full run separate from all earlier receipts. It precedes
the readonly-byte connector below.


Full discovery at e240aa176 passes2796 tests/549.910s, actual test exit0 and detached
completion record0 with unchanged HEAD. It covers the earlier scalar/Result/public worker checkpoint. Earlier
2773/2160 passes and both failed2766 runs retain their original revisions; the
procfs observer fix does not relabel those failures.

A later correction34358e6d3 preserves original public effect bounds after module
linking. The old lib2/S_EFFECT versus imported-entry0 counterexample is retained.
At2b105d7bd, ten normal CLI checks match five accepts/five S_EFFECT refusals;
23focused methods pass normal/-O. Two valid APIs and four generated Core products
remain identical. [Qualification](tests/effects/imported-bounds/QUALIFIED.json).
The2796 full run precedes this correction; no native rerun is claimed for it.

## Next action

Joined-tail exact-error propagation ae004040b qualifies16Reference/36native,
52commands0 and60Source normal/-O. [Qualification](tests/concurrency/joined-propagation/QUALIFIED.json)
separates equal error words from actual phase vectors. Application refusal joins;
launch refusal does not start; worker traps and earlier guards still win.
Prelude propagation and observation misuse remain refused. Full2796 predates it.

Source-defined scalar-payload named outcome workers11189fdc5 qualify atd7e7cdf65:
16Reference/36native,52commands0 and65Source normal/-O. Active-tag Bool/scalar
payloads and ordinary Empty are observed through public policy; private padding
is still UNOBSERVED. [Qualification](tests/concurrency/named-outcome-workers/QUALIFIED.json).
Direct nested record workers d4872ab15 qualify at74f6dd4fb:16Reference/36native,
52commands0 and69Source normal/-O. [Qualification](tests/concurrency/record-workers/QUALIFIED.json)
observes snapshot/field behavior through public scores; private leaf words remain
UNOBSERVED. Record-bearing Result/named workers a4ba0ffb5 now qualify at
e0f238795:16Reference/36native,52commands0 and73Source normal/-O. Their saved
record/outcome payloads preserve snapshots and exact alternatives under the
[qualification](tests/concurrency/record-outcome-workers/QUALIFIED.json).
Private4/5word layouts/padding stay UNOBSERVED. Both record gates and full2820
are retained and download-verified under task-record-values-linux.

One incoming normal readonly Bytes task root is implemented2bd7b2e98 with
81focused Source methods passing normal/-O. It forwards the immutable descriptor
while scalar actuals remain distinct snapshots. Original edit bindings, including
call-local readonly downgrades, windows, Words and stored descriptors are refused.
The corrected receiver atfbaa8e022 passes16Reference/36native,52commands0 and
actual runner/supervisor0. Full input/canaries and actual pthread phase vectors
match; emitted Core actually forwards the shared immutable descriptor and distinct
scalar captures.85focused methods pass normal/-O. The first644d16025receiver
parser failure remains separate. [Qualification](tests/concurrency/readonly-byte-workers/QUALIFIED.json).
Raw release retention is in progress. Independent mixed-package controls are
frozen at7716052bf under [the interop packet](tests/package-interop/independent/CONTRACT.md):
12 manual runtime rows,7 static obligations and5 reused effect cases, all unrun.
Next direct known copyable record captures
need per-occurrence flattened snapshots; an independent packet is preparing.
Repeated Words/span captures remain deferred: Core's same-incoming Bytes
manufacturing does not apply to span, whose actuals require distinct places. Owning/Core-backed types and compound
captures remain excluded. No new physical task ABI is selected.

Earlier owning records/results, byte/word libraries and tool milestones remain
qualified at their saved pins. Use [the wrapper guide](tests/records/owned-wrappers/README.md),
[feature ledger](FEATURES.md) and [history](history/README.md); do not recreate them.

Paired D204/C215; reviewed Core16c39a49d/814paths. Atlas [localhost8791](http://localhost:8791/)
serves D204:1154 HTML pages/189462 local links check0; no fresh browser check. Port8787 is
another project. All owned native ELF outputs are retired; no Rust outputs. Shared
active Core cache (~2GiB) is retained for imminent checks. Prebuilt tool association
remains UNKNOWN in the receiver receipts. No native theorem, token/speedup gate,
complete resource coverage or full-language completion is claimed.

Peer full regression at df9c82e62 includes the import fix: Linux2803/2803 no skips,611.669s; Mac2765 passed/38 skipped,364.925s. [Separate receipt](tests/effects/imported-bounds/STATUS.md#full-surface-regression). Joined-tail/named-outcome work comes later and is excluded from those runs.
