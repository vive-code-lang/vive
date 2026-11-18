# Future counted compound joins

Proposed only, after modular success; no implementation patch, target execution,
output calibration or tracked change. Suggested future subject:
`feat(surface): admit compound joins in outer count bodies`.

The existing standalone all-marked count profile is viable. In
Profiles/FailureScopes.admitGraph, usesCount/loopScope are aggregate graph facts;
wide count stacks require only marked acquisitions, an actual counted function
with multiple markers, current per-function limits and no acquisition nested
inside an active loop. Profiles/Counts additionally excludes module/imported
private count scopes, pending resources/private operations, explicit resource
instances in scoped count graphs and public owner interfaces. ownerLimit and
singleCountOwner remain authoritative; do not infer a larger budget from the
presence of a count elsewhere. The four draft Sources use only two ordinary
marked duties per function within the existing four-owner all-marked profile.

## Small safe seam

Keep the future modular non-loop compound route unchanged. Add a separate private
Walk route fact derived from actual admitted metadata:
marked AND usesCount AND loopScope AND NOT moduleScope. This is trusted existing
compiler provenance, not an unforgeable Profile or new CLI/provider option.

That route fact alone is insufficient: usesCount is graph-wide. A graph can have
an admitted counted function and an unrelated admitted one-owner while function.
Do not use `!loopScope || usesCount` to permit both. Add one private Walk context
bit, initially false, true only while checking the BODY of an OUTERMOST `.count`
statement. It is independent of iterationBody, whose meaning is acquisition
permission and must not be repurposed.

In the existing loop/check traversal:

* Both header contexts set the new bit false, preserving all existing header
  custody/iteration behavior. Count endpoints remain once-only expressions and
  receive no new compound permission, including when nested in an outer count.
* The body context sets it to `(statement is .count) && c.loops.isNone`.
  A while body, nested count body, or count inside a while therefore receives
  false. Branches and statement-match arms within an outer count preserve it.
* Permit a policy-bearing compound site only through the old non-loop route OR
  the count route fact AND that local body bit. Default/direct/package contexts
  have no profile authority; outside-loop and post-loop sites in a counted
  profile remain denied initially. This grants no general loop capability.

All of this can live in Ownership/Check.lean: private Walk fields,
loopHeaderWalk/loopBodyWalk and their single block call site, functionWalk route
initialization, and the compound-policy fence. No new Profile fields or linked
name remapping are necessary for this bounded scope. Keep exact typed-site
purity, current caller/helper signatures, ordinary-finalizable-duty eligibility,
ordered sameState, loop/backedge/transfer checks and every budget unchanged.
No code has been written for this design.

## Why existing lowering is a plausible fit

Ownership.Check already compares full ordered duties before/after a loop body
and on break/continue, including policy identity. No actor acquires, takes or
settles an owner inside the count. Break and continue preserve the entry tuple.

Aggregate.matchValue restores and checks the complete ownerFailure,
ownerParent and ordered ownerScopes before/after each selected vector arm and
join. Body's count emits one saved endpoint, an immutable index, explicit test,
step and stop labels, scoped body lowering and bounds invalidation. Its loop
context maps continue to step and break to stop. Neither Aggregate nor count
needs a new connector for word vectors. Scalar totals carry values across
iterations; the complete selected aggregate is consumed inside its iteration.

Ordinary Err inside or after the loop still reaches returnError, guarding each
terminal Result before keep discards or replace selects its error. Selected
conversion/payload traps use the raw refusal chain, close all remaining duties
and preserve outer failure without guarding already-ignored terminal payloads.
TerminalTails may be requested by normal loop metadata; its direct sharing
trigger is a while-tail shape, not this count-tail shape. It must not be claimed
as a new counted-compound proof or an invented required rewrite.

Plain risk: this is a checked Source composition argument, not execution
qualification or a native theorem. Repeated aggregate assignment, break/continue
bounds and cleanup restoration must be observed independently. Root's current
ordinary linked-Err fix is a prerequisite checkpoint, not something this draft
implements. No ABI, provider grant, compiler budget or ownership phase change.

## Four complete actors and sixteen manual histories

record-control.vive / record-candidate.vive and named-control.vive /
named-candidate.vive expose run_keep/run_replace(limit:Count,mode:Mode) returning
Result[Total,Code]. Count0..3, Mode0..5, Total/Code0..255; private Done0, Step0..2,
Positive2..9, Tiny0. The provider is the existing stack-four library without
changed callbacks, grants, headers or models.

Controls call a statement-match helper; candidates produce the record/outcome
vector with an expression match inside the same actual count. Helpers called
from candidate subtrees are scalar-only probe/safe; no aggregate helper call is
given new purity authority. Record Pair contributes 29 on index0 and 73 later;
named Have(Pair(2,9)) / Short(7) contributes the same values, using actual payload
and asymmetric-layout padding. No aggregate result is unused.

CASES.json contains eight independently authored literal rows per shape:

| History | Entry policy | limit,mode | B; A terminal | Expected |
|---|---|---|---|---|
| zero iterations | keep | 0,0 | Ok0; Ok0 | Ok0 |
| three iterations | replace | 3,0 | Ok0; Ok0 | Ok175 |
| break before index1 | keep | 3,2 | Ok0; Ok0 | Ok29 |
| continue skips index1 | replace | 3,3 | Ok0; Ok0 | Ok102 |
| selected guard at index1 | keep | 3,4 | Err256; Ok1 | outer false, output untouched |
| ordinary Err after count | keep | 3,1 | Err4; Err3 | Err175 |
| ordinary Err after second contribution | replace | 3,5 | Err4; Err3 | Err3 |
| explicit B finalizer ? | keep | 3,0 | Err4; Err3 | Err4 |

Every row opens A1/B2 and physically closes B then A exactly once; no C/D opens,
all finalizations [1,1,0,0], no owner live afterward. Err256 is outside authored
Code0..255 and Ok1 outside Done0; on the selected-trap route both are ignored
while finalization still proceeds. The original carried in-loop error is102;
replacement ultimately publishes A's Err3. Zero is a genuine no-body path, and
continue contributes29+73 rather than175. No target output supplied these values.

Prospective prechange baseline: controls admit, candidates refuse S_UNSUPPORTED
at the current compound-policy fence. Future extension must admit both with the
same selected APIs, provider authority, physical close history and actual Core
admission on both call modes. These are not run results.

## Continuing refusals and additive adoption

FENCES.json includes a complete paired append recipe for a one-owner while site
in a graph that already has the positive counted functions. Its helper-call
control must admit; its compound candidate must still refuse. This directly
catches the unsafe graph-wide `usesCount` disjunct without adding runtime cases.
Nested count/while bodies, headers/endpoints, post-count scoped sites, incoming
owners, fifth markers, inside-loop acquisition, mixed marked/unmarked promotion,
retained/pending/operand/owning carrier values and helper/provider authority all
remain outside this bounded permission.

Current modular RawRoute count and while overlays MUST STILL REFUSE now; no
existing file or expectation was modified. Only after separately authorizing
this future feature may the exact old counted-overlay refusal be adopted with
additive metadata recording its old recipe/status. Preserve original RawRoute
bytes and original report. Its old aggregate command will fail at the newly
adopted count assertion if rerun under the future compiler; a successor route
fixture must retain the still-required default/while checks while explicitly
adopting that one count row. Do not call the old command unchanged-passing or
rewrite its former refusal as an original success.

Root's next step, if desired after modular delivery, is review/freeze/baseline
these Sources and independent values, then implement the local context gate and
focused refusal/control coverage. No targets/builds/Git/network were used here.
