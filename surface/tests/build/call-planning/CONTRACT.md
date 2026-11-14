# Bounded opt-in scalar call-mode planning

Independent scratch packet; Root owns selection/compiler/specs. The exact Surface
paragraph in benchmarks/results/2026-11-14-compiler-scaling/README.md reports the
historical255 authored bytes ->1026 inline Core lines versus220 shared at five
doubling levels; inline hit slots at six, while shared reached eight/325lines.
Those are the pinned audit's observations, not measurements of this new packet.
No study restore, target execution, build or tracked/HEAD action was performed.

source.vive and CASES.json freeze six manual pure-scalar behaviors: duplicated
helper use, two deep shared DAG roots, a checked helper failure before later*0,
noncommutative argument positions/snapshots, and private Bool parameter inference.
Use the unchanged values across explicit inline/shared and evaluated auto routes.
Deep explicit-inline S_LIMIT is an emission refusal, distinct from a runtime trap.
The argument value control does not prove temporal order or call counts; preserve
existing left-to-right evaluation without claiming unobserved side-effect evidence.

Propose **opt-in --calls auto** for callable exports and their pure native-library
or grouped packaging, all using the same per-root planner. Keep the
current default inline and explicit inline/shared behavior/bytes unchanged.
After normal whole-program typing/inference/admission, require a closed pure
scalar Source graph: numeric/Bool signatures and bodies, no records, outcomes,
resources, providers/foreign/host/views or other specialized profile grants.
Source recursion/cycles remain refused. Unsupported auto profiles must report
an explicit profile refusal, not silently alter the user's requested mode.

Selected deterministic bounded planner: after completed typing/inference,
compute E(f)=1+sum(E(callee)) over authored Source call occurrences, memoized in
acyclic dependency order. Repeated call edges must not collapse into a set.
Saturate at129, one above the existing128 Emitter.function expansion budget;
never enumerate the inlined tree or grow arbitrary-precision expansion counts.
Decide per selected root; unused deep helpers do not force shallow roots to share.
Global eligibility still checks the complete graph, including unused declarations.

If E(root)>128, select existing shared emission directly. Otherwise attempt the
existing bounded inline emitter. In this packet deep6 has E128 and can reach the
slot-budget fallback, while deep8 exceeds128 and takes direct shared selection.
These are structural control obligations, not a claim that either new product
was emitted or admitted. No AST64/replication-ratio heuristic is selected.

Retry shared from a fresh emitter only when inline emission raises its structural
slot/instruction/expansion budget S_LIMIT. Catch that emission phase explicitly;
never retry checker/admission limits, S_TYPE, S_RESOURCE, Core refusal,
compiler/linker/IO failures or runtime traps. Keep existing budgets, freshness
checks and complete checked programs intact. Publish no partial inline text/maps.
If shared also refuses, preserve the original inline budget cause and final shared
failure. Record planner bookkeeping only under auto, outside stable API/ABI bytes.

This preflight avoids expanding repeated trees just to rediscover the existing
128-call budget, with bounded arithmetic and one summary per body/call edge.
It does not predict every slot/guard/snapshot/instruction count.
Bounded fallback handles those existing limits with less new modeling, at the
cost of one discarded inline attempt. Fallback-only is simpler but pays that
attempt for every large repeated DAG; broad S_LIMIT retry would hide admission
errors and is not proposed. This hybrid can be evaluated before any default or
hybrid per-function placement change. It claims no optimal runtime/binary choice,
compiler-speed result, whole-agent gain or new Core instruction/ABI.

Suggested eventual Conventional fixture subject:
`test(surface): freeze bounded scalar call-mode controls`.
