# Core execution plan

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
| End-to-end compiler phase costs | Shared source-graph/export-batch analysis and recent import separation | Pin workload/target/flags; separate cold/warm checking, specialization, C generation, native compilation and linking; report CPU/RSS and full edit-to-result latency. Preserve diagnostics and unchanged application products where expected. |
| Retained-code attribution | Start from the checked export graph and retain the reason for each edge | Trace procedures, instances, callbacks, descriptors, disposers, foreign adapters and runtime roots into objects/linker maps. Record symbols/sections and dependencies; DT_NEEDED or ELF size alone cannot identify scheduler retention. |
| Refusal-preserving optimization | Existing checked bounds, original-path fallback and independent native/reference suites | Preserve branch/status, owner identity on each exit, caller bytes and output sentinels, allocation/cleanup traces and partial writes. Budget exhaustion may keep the original checked path; required safety evidence never falls back to unchecked execution. |
| Bounded native disposal | Core-owned recursive-owner disposal fix identified in review | Iteratively construct a deep owner tree, dispose its original residents and check cleanup order/counts, allocation refusal and bounded native stack use. A modeled release or a successful shallow test does not establish safe native destruction at depth. |

Core already implements the relevant source graph, custody checks and selected optimization/model proofs. Extend and profile them rather than introducing a duplicate graph or parsing emitted C to infer semantic roots. Existing performance handoffs retain their original source/tool/hardware scope; this plan is not a fresh measurement.

Core found a native-stack overflow in the private recursive-record candidate
(`9da3b951`, integrated as `61fe950a` on public `6afb6345`) after iterative
construction. The correction uses live storage descriptors for a walk that
allocates no traversal memory and whose native stack is independent of descendant
depth. The maintained [iterative construction and disposal fixture](bench/owned-vector/recursive.vive)
checks automatic and explicit disposal on a 128 KiB stack. Independent fixed-issuer
checks covered cleanup order, refused allocations and original opaque-host
addresses. These are finite native observations; [DESIGN.md](DESIGN.md) retains
the renderer, compiler and host trust boundaries. Surface's failure-scope work
proceeds independently.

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

## Retained failure-scope coordination

The following retains the original bounded handoff. Current implemented Surface
status and later qualification are recorded in the [Surface plan](../surface/PLAN.md).

Surface first implements a bounded failure-scope experiment using the present ABI, explicit keep/replace error policy and explicit success consumption. Support the reviewed declaration query and both call exits; do not conflate a call consuming on both exits with one returning an owner on refusal. Core's independent review identified malformed finalizer Err(5) and explicit return Err while two owners are live as necessary named cases. [Surface plan](../surface/PLAN.md) · [frozen proposal](../surface/tests/resources/failure-scope/PROPOSAL.md).

Before public Surface admission, review the affected paired specs/VC mappings. The isolated experiment does not widen Core grammar or host authority. General stored owning sums, asynchronous settlement and progress still need their own contracts.

## Transformation obligations before representation wins

Allocation motion is a useful control. A common first allocation may move across a pure predicate only when the selected profile's status/effect observations are preserved. If an arm writes a caller byte before allocation, denied allocation must retain that write. Empty views may refuse before any allocation attempt. Cross branch choice, denied attempt, visible bytes and cleanup under the independent receiver. Preserve the negative case even if a narrower positive rule succeeds.

For layout, borrow, sharing, storage reuse and guard removal, retain exact identities and aliases, active loans, initialization, ordinary refusals and modeled traps. Proof-only metadata may erase; runtime guards and unresolved duties may not. Reuse a proven boundary fact only over its valid lifetime and region. An opaque provider's declared Surface range is not proof that its returned word is valid.

Backend admission must state width, overflow, IEEE/bitcast/NaN, endianness and representation limits. The mathematical interpreter agreeing with a law does not certify a C representation or trusted adapter. Continue independent actual host-data/ABI tests.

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
