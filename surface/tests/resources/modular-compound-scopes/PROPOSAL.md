# Next candidate: modular non-loop compound failure scopes

Source-only proposal, unbuilt and unrun. Root owns implementation and qualification.
Suggested future subject: `feat(surface): compose compound joins with modular scopes`.

Recommend modular before counted scopes. This gives private resource algorithms
an ordinary reusable scalar wrapper while retaining the existing checked ownership
and cleanup mechanism. It does not introduce owner-bearing public APIs, imported
private helper calls or package artifacts. No measured agent-cost or performance
claim follows.

## Exact implementation seam

Current Ownership.Check.functionWalk derives its private compoundScopes route fact
from successful FailureScopes.Profile metadata with four conditions: marked,
!moduleScope, !usesCount, !loopScope. A modular extension would remove only
!moduleScope. Keep the existing Profile transport/default {}, typed function/site
purity proof, per-duty ordinary finalizable eligibility, exact nominal errors,
ordered sameState and current function owner budget. There is no proposed code
patch in this draft; first freeze and baseline the complete Sources below.

FailureScopes.admitGraph already admits normal modular scopes, including a root
with ordinary imports, and inspects every loaded declaration. It rejects public
resources, mixed policies per marked function, incoming owners, pending/private
operation mixtures and modular marked loops; complete propagation and budget
rules remain. Profile.moduleScope records actual graph topology. Exact original
lexical Profile must continue coming from Frontend, not a package/default-route
construction. Existing normal admission is exercised independently by
surface/tests/component/test_module_failure_scopes.py, particularly the normal
vs internal API/Core comparison; historical module ADMISSION.md's old owner cap
is not a replacement for current source limits.

Resolve.linkGraph retains canonical type/call/finalizer origins and remaps private
worker declarations. Provider.Prepare.target uses an explicit target or final
qualified component to bind the real checked producer; resourceTypes preserves
Source resource identity even when physical carriers coincide. Worker.Lease and
worker.finish remain private. No nominal equivalence follows from the stack-four
Lease carrier. The root's unused finish()->Bool decoy must not retarget cleanup.

Aggregate.matchValue restores complete ownerFailure, ownerParent and ordered
ownerScopes for each arm and join. Import boundaries do not create a second
cleanup stack: the worker is lowered from its already linked checked function.
Ownership.Lower.returnError/clean continue to distinguish guarded ordinary Err/?
publication from raw-trap cleanup. Frontend graph freshness and ScopeBudget's
whole-unit expansion cost remain unchanged. Actual source maps must still point
to worker.vive for the selected compound sites and private finalizers.

## Why count is later

The existing counted stack profile is real (count-four/scopes/program.vive and its
qualification), with acquisition outside the loop, current four-marker/all-marked
limits and narrower mixed-stack rules. Ownership checks preserve exact duties on
backedges/break/continue, and Aggregate snapshots are usable inside the loop.
However a count extension also needs independently chosen zero-iteration,
repeated-iteration, break/continue, in-loop selected-trap and post-loop ordinary
cleanup histories. Frontend's terminalSharing metadata invokes TerminalTails.plan for the normal
loop profile. Its current rewrite trigger is a while-tail shape, not a direct
count-tail rewrite; a simple count actor need not produce any rewrite. Body's
count lowerer resets bounds and preserves lexical cleanup state, but it does not
itself constitute a new compound-loop certificate. Preserve both
!usesCount and !loopScope in the next modular change; qualify the interacting loop
profile separately rather than treating a predicate deletion as its evidence.

## Four complete prospective Source files

control/entry.vive and control/worker.vive use ordinary statement helpers.
candidate/entry.vive and candidate/worker.vive use expression-valued compound
matches under using keep/replace. Entry files are identical. The worker's four
entries are record_keep, record_replace, named_keep, named_replace. Each exported
wrapper takes exactly flow:w.Flow (0..2) and gate:w.Gate (0..2), returning
Result[w.Score,w.Code] with Score0..99 and Code0..63. Public root APIs must expose
only those closed worker-qualified scalar contracts, never Lease/finish/Pair/Choice.

CASES.json selects eight of the prior independently authored literal histories:
record/named normal29 and alternate23, record ordinary keepErr29/replaceErr3,
named whole-statement ? keepErr4 and named selected trap with malformed raw
BErr64/AOk1. Normal/ordinary histories openA1/openB2, closeB thenA exactly once;
all end with no live resources. Raw trap returns outer false, preserving output
sentinels, while still attempting both finalizers. These are inherited manual
expectations, not fresh qualification or compiler-derived outputs. Gate2 selects
Pair(2,3)/Short(2), making compound data and named asymmetric-layout padding
observable. Gate1 attempts Positive(1) and traps with both duties live.

Expected old baseline: both controls admit normally; each candidate refuses
S_UNSUPPORTED at the existing compound-policy fence. Expected after extension:
both treatments admit; selected APIs and computed behavior agree under both call
modes. These statuses have not been run here.

## Continuing refusal/control obligations

Retain existing complete controls and mutation recipes rather than changing
historical bytes. test_module_failure_scopes.py supplies public-resource
S_SCOPE, imported private-call S_VISIBILITY, mismatched nominal S_TYPE, mixed
policy S_SCOPE, unused invalid imported body S_NAME, retaining-finalizer
S_LIBRARY, incoming-owner S_SCOPE, hidden acquiring-helper S_RESOURCE, source
retarget/staleness and expansion-budget neighbors. Apply their relevant recipes
to the newly frozen graph only if Root elects to adopt new explicit cases.

Keep the default Pipeline route refusal from compound-failure-scopes/RawRoute.lean.
Count/loop candidates remain outside this change; preserve count-four/scopes
negative/fifth-count-scope-owner.vive and marked-acquisition-inside-count.vive,
and existing mixed-marked/unmarked cap controls. Owning/nested outcomes,
retained/operand/pending/carrier duties, aggregate helper parameters/results
inside the certified expression subtree and provider/finalizer authority are
unchanged. New package/default-route profile construction is not authorized.

Next action: Root reviews/freeze-baselines the four Sources and manual rows,
then removes only the moduleScope route condition if still desired. No Core,
ABI, grammar or new trusted provider dependency is required by this proposal.
