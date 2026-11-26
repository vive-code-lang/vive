# Core execution plan

[Joint Surface and Core plan](../docs/surface-core-plan.md) tracks the current
collection qualification, shared interface decisions and product gates.

Use this document for proposed Core work and acceptance evidence, not as a list of missing compiler features. The [compiler-scaling qualification](../benchmarks/results/2026-11-14-linear-compiler/README.md) already records delivered indexing, graph traversal, frame and package changes. Remaining scaling work concerns expanded generic instances, wide joins, package images and root-specific specialization; the original [scaling design](../docs/research/compiler-scaling-design.md) remains a dated proposal.

This is the Core team's execution plan after the owner-approved [Bend 2 study](../docs/research/bend-2-source-study.md). Jeff's team owns Core implementation and its validation. [DESIGN.md](DESIGN.md) defines the existing design and trust boundary; [the Core spec](spec/SPEC.md) and the paired compatibility contracts remain authoritative. This plan does not adopt Bend's type theory, tagged-word ABI or runtime.

Evidence grades stay explicit: existing Core mechanisms have the scopes recorded
in their source/receivers; the Bend study has source inspection and finite local
checker/native/JS probes; new work below is proposed until independently qualified.
Peer handoffs retain their reported source/tool pins and are not fresh local
measurements. Surface owns its source and lowering experiments; Core owns the
checker, native/runtime work and joint interface review.

## Immediate priorities

| Work | Build on current Core | Acceptance evidence |
| --- | --- | --- |
| Reviewed obligation coverage | Existing VC/SF/RP contracts, source checker and finite library/model proofs | Track the statement, specification dependencies, assumptions and exact model/native scope. Missing, weakened or unsupported obligations remain visible. Do not replace independent behavioral expectations with generated answers. |
| Remaining compiler scaling | Delivered compiler-scaling qualification and shared source-graph/export-batch analysis | Pin workload/target/flags; separate cold/warm checking, specialization, C generation, native compilation and linking; report CPU/RSS and full edit-to-result latency. Preserve diagnostics and unchanged application products where expected. |
| Retained-code attribution | Start from the checked export graph and retain the reason for each edge | Trace procedures, instances, callbacks, descriptors, disposers, foreign adapters and runtime roots into objects/linker maps. Record symbols/sections and dependencies; DT_NEEDED or ELF size alone cannot identify scheduler retention. |
| Refusal-preserving optimization | Existing checked bounds, original-path fallback and independent native/reference suites | Preserve branch/status, owner identity on each exit, caller bytes and output sentinels, allocation/cleanup traces and partial writes. Budget exhaustion may keep the original checked path; required safety evidence never falls back to unchecked execution. |
| Native disposal beyond the qualified fixtures | Implemented allocation-free recursive drop traversal and maintained bounded-stack fixture | Extend independent native coverage where new owning layouts or host boundaries require it; preserve cleanup order, refusal and original-address observations. |

Core already implements the relevant source graph, custody checks and selected optimization/model proofs. Extend and profile them rather than introducing a duplicate graph or parsing emitted C to infer semantic roots. Existing performance handoffs retain their original source/tool/hardware scope; this plan is not a fresh measurement.

The allocation-free recursive-drop traversal is implemented and has a maintained [bounded-stack fixture](bench/owned-vector/recursive.vive). Its finite native checks do not prove arbitrary generated C correct.

## Value use and call transport

The [joint review](../docs/research/value-use-and-call-transport.md) adds the
[Core qualification plan](design/value-transport-plan.md). Reuse current
SSA/places, semantic admission checks and native input plans. Inventory
`ScalarInputs.checkCalls`/`preserves` separately from optional optimization facts;
closed-graph body dependencies need published promises or mandatory rechecks
before separately checked callers rely on them. Preserve Core marked/`val`
copies, ordinary formal write-back/occupancy and Surface's distinct snapshots.

S1 freezes read/identity/capture/pinning/duty counterexamples; S2 selects a useful
pilot after current-code inspection; S3/G2 measures complete agent tasks; S4/G3
qualifies interfaces, invalidation and budgets; S5 qualifies scripted then real
adapters; S6 compares representations within delivered profiles. Full application
parity/deployment remains S7/G6. These obligations supplement existing priorities;
they do not mandate #205 or another pass before its present cost is established.

Keep snapshot/place/stable-read, strict/capability/current linearity, pinning and
sharing alternatives open. Declared target variants follow their frame/profile
contracts; ordinary optimizer facts cannot change source meaning. Actual default,
semantic or ABI adoption still requires independent evidence, an explicit owner
policy choice and paired-spec review. No compiler/native proof or performance
gain is established by the research-plan update.

## Independent direction review: bounded follow-ups

The Lean frontend now serves standalone Surface modules, mixed package members
and framed Core procedures. The delivered CorePerf study retains its separate
M5/Xeon timing and unchanged-product evidence. Extend that implementation rather
than the retired Python compiler; preserve standalone resource controls and ABI.

The [post-Lean contract review](../docs/research/lean-surface-contract-derivation.md)
keeps physical declaration projection distinct from Source refinements/effects.
Surface's next internal drafting experiment must reuse actual checked plans and
recheck generated ordinary declarations. Core need not change its source, ABI or
custody rules for that scalar experiment. Any later owning inquiry must reuse
the existing binder and grants, not a second host-side authority. Continue
retained-root attribution before carrier/sharing trials; no new backend or
optimization default follows. The initial second Fable attempt ended on quota;
its [resumed report and independent corrections](../docs/research/fable-second-review.md)
are now available. Advice remains separate from implementation and measurements.

The scalar drafting replay now passes, but its first template+mapping input loses
to an explicit prototype-bearing Source file (130/133 versus103/105 tokens).
This does not motivate a new Core interface. Existing full-module `inspect`
already returns actual owning plans; reuse it before extracting another inquiry.
Source-contract reuse and complete task cost remain the next authoring questions.


The owner-requested [Fable 5.2 review and corrected dispositions](../docs/research/fable-direction-review.md)
adds candidates to the existing priorities; it does not select a new ABI,
object model or default. Jeff owns Core implementation and scheduling.

- Inspect whether the current built `vive` can expose the declaration projection
  used by Surface before adding another executable or daemon. Measure cold/warm
  query latency, installation size and memory against the current path.
- Inspect existing nominal/host-owned foreign contracts before proposing direct
  nominal handle formals. Preserve exact grants, per-exit custody and trust;
  fewer authored pack/unpack wrappers need not mean faster native code.
- Reproduce the historical cold-export regression at current source/tool pins,
  then attribute checking, expansion, C emission, Clang and linking separately.
  Keep wide-join/generic/package budget and correctness tests; prioritize further
  optimization when current workload costs justify it.
- Extend retained-root attribution toward an emitted per-symbol reason map.
  Verify pure leaves import no scheduler/thread roots and count required adapters,
  libraries and sidecars alongside the main file.
- Consider a small-result carrier pilot under the [transport plan](design/value-transport-plan.md).
  The existing `--value-root` host carrier and fused callable wrappers are
  controls, not missing features. Identify an actual internal worker/package
  edge before another mechanism. Start with one full word plus status, or a proven bounded tag/payload; preserve
  canonical adapters, input write-back, failure sentinels and staged output.
- Later compare representation-class body sharing with specialization and linker
  controls, including provider/destructor/address identity and total dispatch
  costs. No sharing default or mandatory runtime is selected.

Identical-body deduplication and representation-class sharing solve different
problems. Retain both as conditional alternatives against current compiler/linker
controls, including GCC's `-fipa-icf` and actual address-significance metadata.
Preserve signatures, relocations and observable identities. Linker maps explain
physical retention while graph reasons explain semantic selection; neither
automatically replaces the other. The review's percentage cutoffs are untested
heuristics, not requirements or measured optima.
- Compare selected native idiom renderers with facts-only emission on their actual
  workloads/hosts before adding or retiring renderers. Keep the current C backend
  as the baseline; a new backend needs a demonstrated bottleneck.

Surface's immediate candidate is consumed-owner multi-arm call planning using
existing Core authority. Share new call-plan abstractions with that work and the
batched structured-body lowering; do not create a parallel semantic graph.
Ordinary inferred settlement remains a Surface policy experiment and cannot
change Core custody or silently authorize data loss.

The later [authoring controls](../surface/authoring/consuming-variants/README.md)
retain a hand-written Core control and a separately corrected close-error policy.
Ten contexts match the fused shared Source candidate, but do not cover all policy
arms. Source remains below its minimum 2x gate; common provider cost stays visible.
Literal-formal write refusal is required semantic admission, not an optimization
failure. Preserve it while comparing transports. This study motivates simpler
checked binding reuse and per-function planning, not a new Core object model or
ABI default.

## Retained failure-scope coordination

Surface owns the failure-scope qualification and its retained evidence. Consult the [Surface plan](../surface/PLAN.md) before proposing a Core interface change.

## Transformation obligations before representation wins

Allocation motion is a useful control. A common first allocation may move across a pure predicate only when the selected profile's status/effect observations are preserved. If an arm writes a caller byte before allocation, denied allocation must retain that write. Empty views may refuse before any allocation attempt. Cross branch choice, denied attempt, visible bytes and cleanup under the independent receiver. Preserve the negative case even if a narrower positive rule succeeds.

For layout, borrow, sharing, storage reuse and guard removal, retain exact identities and aliases, active loans, initialization, ordinary refusals and modeled traps. Proof-only metadata may erase; runtime guards and unresolved duties may not. Reuse a proven boundary fact only over its valid lifetime and region. An opaque provider's declared Surface range is not proof that its returned word is valid.

Backend admission must state width, overflow, IEEE/bitcast/NaN, endianness and representation limits. The mathematical interpreter agreeing with a law does not certify a C representation or trusted adapter. Continue independent actual host-data/ABI tests.

### Validate existing motion before expanding it

Use the existing `Optimize/Loops/Motion.lean` and native ordered-loop
rendering as the first subjects, not a new motion pass. Check two obligations
independently: the available value equals the original SSA value at every
replaced use, and earlier evaluation cannot change refusal, observable
prefix, or termination. Include zero trips, an empty first lap, and exactly
one recurrence update on each completing backedge. A fallible initializer
before a guard must fail the placement check even when its value would match
in every successful iteration. Compare actual selection and Reference/native
behavior with the pass on and off at `-O0`/`-O2`; unknown or budget exhaustion
uses the ordinary plan. Treat modeled preservation separately from C rendering.

The [selected-motion validation replay](../docs/research/math-corpus-coverage/experiments.md#validate-the-selected-core-motion-plan)
checked both existing speed bodies and independently found three completing
edges. It rejected a wrong cached expression, a missed or doubled update
on each edge, and speculation across a bypassing checked divide. This
qualifies only the fixture-bounded modeled check and native observations.
Keep it offline; no new optimizer permission or runtime cost.

Next, coordinate one scalar signed-predicate lowering proof on actual Surface
output. Only pursue a wider algebraic guard search if existing loop and SSA
facts demonstrably miss a material case. The [joint research record](../docs/surface-core-plan.md#research-follow-ups-after-the-bounded-pilots)
pins the controls and translator/host assumptions. The explicit-wide tests
do not authorize early narrowing, trap removal, or default widening.

## One small translation-evidence pilot

Coordinate one named Surface-to-Core rule, such as checked propagation or failure cleanup. Evidence should identify the intended source statement and both custody exits, not merely a well-typed target. Retain the C compiler, renderer and OS assumptions explicitly. Verify that proof-only edits preserve the selected native artifact without linking Lean, a solver or a proof interpreter into the target.

Do not replace current Core proofs or the independent Turing-model project. They use different semantics/toolchains and do not establish a general Surface/native refinement theorem.

## Runtime and deployment trials after the contracts

Compare separate leaf, sequential, scoped CPU-task and optional GPU profiles. Pure leaf programs must retain no scheduler, event loop, GPU compiler/source or unused proof machinery. Count complete required libraries and sidecars; report disk bytes, mapped/BSS memory, startup and measured RSS separately. Pair every size result with equal useful behavior and runtime/compile costs.

An optional pure/disjoint fork/join library must compare sequential, fixed balanced and adaptive scheduling on balanced, skewed, tiny and failure-heavy workloads. Include dispatch refusal, fallback and join order. The existing worker-return and finite channel certificates remain separate from general scheduler fairness or deadlock freedom. A balance estimate may guide optimization, never establish safety/progress.

## Cache and evidence publication

Publish checked artifacts atomically from private build directories. Test concurrent writers, interruption, truncated replies, stale body/spec dependencies, wrong tools/targets/flags and moved roots. A public API fingerprint alone does not establish proof/provider-behavior freshness. Reuse the existing revision/dependency discipline; no new repository source-hash policy is selected here.

## Decision gates

Use existing S1/S4 correctness/iteration, S5 resource/translation and S6 representation/deployment gates. Surface's minimum 2x whole-agent criterion remains open. Preserve ordinary executable controls when an experimental optimization, proof procedure or executor is inconclusive or loses. Reject required unsupported capabilities explicitly. Update the checkpoints and source pins after material work, publish focused Conventional Commits on main and communicate the tested scope.
