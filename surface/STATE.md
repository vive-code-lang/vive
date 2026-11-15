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
as new cases. Mixed scalar/Result worker widths have unit/Core coverage only.
Generic traversal Plan binding, owners/views in tasks, nested independent launches,
async cancellation and broad resource protocols remain open.

## Full regression and correction

Full discovery at e240aa176 passes2796 tests/549.910s, actual test exit0 and detached
completion record0 with unchanged HEAD. It covers the task features above. Earlier
2773/2160 passes and both failed2766 runs retain their original revisions; the
procfs observer fix does not relabel those failures.

A later correction34358e6d3 preserves original public effect bounds after module
linking. The old lib2/S_EFFECT versus imported-entry0 counterexample is retained.
At2b105d7bd, ten normal CLI checks match five accepts/five S_EFFECT refusals;
23focused methods pass normal/-O. Two valid APIs and four generated Core products
remain identical. [Qualification](tests/effects/imported-bounds/QUALIFIED.json).
The2796 full run precedes this correction; no native rerun is claimed for it.

## Next action

The [joined-propagation packet](tests/concurrency/joined-propagation/README.md),
frozen d4047dd15, is unimplemented. Admit existing exact-error? only after await,
with the same nominal singleton Fault on worker and parent. This deliberately
permits identical launch/application Err0 words while preserving join/trap phases.
Keep prelude propagation and task-observation use excluded. Continue remaining
S2/S5 work after this slice; do not pause at a routine checkpoint.

Earlier owning records/results, byte/word libraries and tool milestones remain
qualified at their saved pins. Use [the wrapper guide](tests/records/owned-wrappers/README.md),
[feature ledger](FEATURES.md) and [history](history/README.md); do not recreate them.

Paired D199/C210; reviewed Core16c39a49d/814paths. Atlas [localhost8791](http://localhost:8791/)
serves D199:1142HTML/187490local links check0; no fresh browser check. Port8787 is
another project. All owned native ELF outputs are retired; no Rust outputs. Shared
active Core cache (~2GiB) is retained for imminent checks. Prebuilt tool association
remains UNKNOWN in the receiver receipts. No native theorem, token/speedup gate,
complete resource coverage or full-language completion is claimed.
