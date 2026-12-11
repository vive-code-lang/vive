# AI-assisted proof and compiler research for Vive

November 25, 2026. Research and implementation proposals, not language rules.
Vive baseline: `725f6afbb87e05eb89fe8b9fb38bae6d0cb057c8`, paired draft
341 / contract 353 (interface review pin `0301ce5e0b94323555785568e10065b6b0ae7911`).
No new source syntax, optimizer, user-facing guarantee, proof or performance
result has been implemented here.

**Recommendation:** use agents to propose witnesses, counterexamples and repairs;
keep the rules they must satisfy independent of those agents. Pilot this on a
small Core bounds transformation and a Surface repair task. Reuse the existing
checker, optimizer replay and editor. Do not start with a general solver, a new
proof language or an ISA model.

## Evidence and selection

The study reads the main results and relevant method sections of all six Google
papers in the November 25 release; it also reviews the four earlier items and
Cogentic system paper. It scans the OpenAI catalogue and samples families 103,
109, 197 and 378-380, rather than claiming a full reading of hundreds of
manuscripts. The compiler survey prioritizes named models, checkers and
conformance oracles over release scores. Three separately launched Astra passes
completed: Cogentic, OpenAI/Anthropic with related papers, and checked compilers.
They agreed on independent acceptance criteria, but nominated distinct first
pilots: a bounds-witness replay, repair feedback and a scalar lowering theorem.
The plan below keeps these as separate evidence questions. Same-model reviews
are neither proof replays nor independent mathematical validation.

Separate four grades: a manuscript claims a result; a published artifact names
what was formalized; a checker replay confirms an exact statement with its
assumptions; a human/source review establishes whether the statement answers the
engineering question. A checked proof about an extracted program is not, by
itself, a proof about the original source, emitted C, C compiler or host.

## Google Research: the November 25 papers

[Release pin][google-release]. The six individual READMEs report completed
Mathlib-only Lean formalizations to be released as companion submissions. The
PDFs are available at this pin; this study did not obtain and replay the promised
formalizations. The [Cogentic paper][cogentic] reports expert checks for the
papers supporting its own evaluation; that does not independently verify this
later release. In the table, the right column is a Vive inference, not a result
of the paper. `L_N[a,c]` denotes the usual subexponential scale in `ln N`;
coefficients in a limsup bound are not concrete running times.

| Manuscript and reading | What it claims | Transfer to Vive, and limit |
| --- | --- | --- |
| [Unconditional integer factorization][factor], Theorem 1.1 and overview of Sections 3-6 | One uniform classical Las Vegas multitape machine for binary `N >= 2`; complete prime factorization, worst-input **expected** bit time `L_N[1/3,105]` and worst-case workspace `L_N[1/3,40]` over coin tapes. Deterministic final primality and product checks. | Search can be expensive and exploratory while acceptance is exact and deterministic. Let offline tools suggest witness paths for existing bounds analysis; the ordinary checker must independently replay them and reject a stale premise. These asymptotics give neither a real-input timing bound nor a reason to implement factoring in Vive. |
| [Discrete logarithms in fixed characteristic][dlog], Definition 1.1, Theorem 1.2 and Section 1.2 | On a valid explicit irreducible presentation of `GF(p^n)` and nonzero inputs, zero-error Las Vegas search returns a checked equality witness or a checked subgroup exclusion witness. Fixed `p`: worst-input expected `exp((2+o(1))(ln n)^2 / ln ln ln n)` bit time including setup. The same expression is uniform in the paper's narrower growing-`p` regime; `ln p = o(ln ln n)` gives the weaker `exp(o((ln n)^2))` bound. | Return either a short positive justification or a concrete contradiction, rather than treating search failure as impossibility. On one private-inference conflict, compare a minimal pair of incompatible ground paths with the full dependency graph. No general DLP, ECC, production crypto or compiler complexity claim. |
| [Exact 1/5-approximate Nash equilibrium][nash], Theorem 1.1, Remark 1.3, proof architecture | Deterministic polynomial bit time and rational output for two explicit rational payoff matrices in `[0,1]`; maximum unilateral regret is at most exactly `1/5`, not zero or `1/5 + delta`. Rational primal-dual witnesses and an exact piecewise inequality support the proof. The fixed iteration bound has astronomical constants. | Prefer a small exact arithmetic certificate for a bounded case split over trusting an approximate optimizer. Benchmark discovery, verification and the unoptimized path separately. This is no practical scheduler, LP dependency or approximate execution policy. |
| [Deterministic factoring and quadratic nonresidues][detfactor], Theorems 1.1-1.3 | Zero randomness; for composite `N >= 4`, finds a nontrivial divisor in `O(exp(3(ln N)^(3/4)))` worst-case bit time. Faster order splitting has an explicit supplied even common multiple of the prime factors' `p-1`; the paper separately claims how to produce that input or a divisor. A separate bound constructs a nonresidue for an odd prime. | Separate a producer proving the assumptions of a plan from a consumer validating and applying it. Measure proof bytes and verifier cost, not just the residual transformation. Equal carrier shape or a mode label is not evidence. No number-theory runtime or change to security defaults. |
| [Log-rank square-root barrier][logrank], Theorems 1.1 and 3.1 | Finite Boolean matrices of **real** rank `r`. Finds a monochromatic rectangle existentially, and bounds deterministic two-party communication by `O(r^(1/2-0.000005))`; this is progress toward, not a proof of, the polylogarithmic conjecture. The argument exploits Booleanity, not merely low rank. | For a small finite profile, group pairs of caller/callee states only after proving that the admission answer and selected transition coincide. Exhaustively check all cells, especially equal layout with distinct nominal/finalizer origin. Use as diagnostic compression first. Not a theorem about ASTs, proof tokens or binary size. |
| [Edge reconstruction at linear density][edge], Theorem 1.1, Corollary 1.2, Sections 1.3 and 3 | A finite simple undirected graph on `n >= 4` with `m >= 1000 n` edges is determined up to isomorphism by the complete multiset of unlabelled edge-deleted spanning subgraphs. Average degree at least 2000 suffices. Uniqueness is not an efficient reconstruction result. | Use single-edge and label mutations to find blind spots in replay/causal summaries. Validate directed edges, exit roles and multiplicity, not an unlabelled graph fingerprint. Actual CFGs are usually sparse, directed and typed; the theorem does not apply to them. |

### Earlier items in the same index

| Source | Method worth retaining | Practical limit |
| --- | --- | --- |
| [Cogentic orchestration][cogentic], architecture and workflow | Independent strategies, adversarial review, then a ledger of checked intermediate results. Pair a proposer with a counterexample searcher; judge both against a held-out checker. Preserve failed attempts. | Comparing two prompts from the same model family does not provide logical independence. Promotion still needs replay, not a vote of agents. |
| [Near-quadratic sample compression][compression], main result | For realizable binary concept classes of VC dimension `d`, a small selected sample and side information reconstruct a rule consistent with the original sample; the paper gives `O(d^2 log^2 d)` sample size (asymptotic). Compare small, reconstructible diagnostic packets against fully retrieved context. | Do not remove tests, count only selected examples or infer off-sample soundness. There is no automatic mapping from compiler evidence to a VC class. |
| [Subadditive prophet inequalities][prophet], main bounds | Independent buyer valuations and static anonymous prices; sharper upper and lower bounds show what this restricted allocation policy cannot guarantee. Compare fixed and adaptive proof-search budgets on equal measured cost when tasks are correlated. | No theorem about work queues, language schedulers or agent token allocation. |
| [Fictitious play convergence][fictitious], Theorem 1 | Explicit finite zero-sum games have a slow duality-gap lower bound even with fixed lexicographic tie-breaking and strict best responses from round two. Include late contradictions in a proof campaign and do not stop based on stable verdicts. | Neither a convergence bound for LLM agents nor evidence that a heuristic search will terminate. |
| [Correlated equilibria in convex games][correlated], main theorem | First-order black-box query lower bound, even for specific strongly convex games. Count oracle interactions and their responses, not simply internal search operations. | Does not contradict the finite, explicit-input Nash result or imply a lower bound for Vive compilation. |

## OpenAI Math: preserve the exact theorem, not the headline

[Repository pin][openai], [history][openai-history], [catalogue][openai-catalogue]
and [verification instructions][openai-comparator]. The README describes the
material as raw research data and reports 730 manuscripts in 375 families and
roughly 42% top-line formalization. Treat those as README figures, not a fresh
inventory: the pinned catalogue and history also enumerate later family IDs
through 380. Releases preserve withdrawals and earlier versions. The October 7
sign-error withdrawal propagated to two dependent manuscripts. Vive should
record the same causal invalidation when the meaning of a premise changes;
historical PASS receipts may remain accurate for their original premises.

| Selected material | Important distinction | Vive disposition |
| --- | --- | --- |
| [378: ETH][eth-lean], formalization scope and catalogue | The paper and the Lean scope give different quantitative bounds for exact counting in fixed-clause-width CNF. Both are subexponential in variable count, with stated polynomial input factors. This does not settle P vs NP; `2^(o(n))` does not imply `2^(O(n^(1-delta)))` for any fixed `delta > 0`, so the claimed bound does not refute the tape paper's Weak ETH. | Keep proof-search budgets and exact failure modes even when an asymptotic claim improves. Do not substitute generic SAT for the existing difference-constraint fast path. |
| [379: Paths, trees and grids][valiant], Theorem 1.1; [Lean coverage][tensor-lean] | Structured state-sum witnesses separate formulas, branching programs, circuits and VNP over every field; the Lean scope distinguishes strict classes and selected border results from stronger explicit exponents not formalized. Hamiltonian-cycle bounds and the permanent exception in characteristic two concern arithmetic circuits. Anthropic's related November manuscript uses separate statements/proofs. | Benchmark equal-semantics summary sharing on path, tree, diamond and wide-join graphs before choosing a compiler search strategy. Static expression reuse and layout sharing are not P vs NP and are not governed by these lower bounds. |
| [379: tensor prices, FFTs and matrix multiplication][tensor-lean], formalization coverage | Separates algebraic gate models and exact identities from actual machine performance. Fourier results require an admissible field; matrix exponent `9/4` is an asymptotic statement in specified arithmetic models, and the exact per-side lower bound in prose is not fully formalized. Sunflower thresholds also have formalization limits. | Compare algorithm work, bit growth, data movement, scratch and deployment roots separately. Exact kernels are possible opt-in library experiments; no language primitive, compiler pass or BLAS replacement follows. |
| [109/379: integer multiplication on tapes][tapes], Theorems 1.1-1.2, [Lean scope][tape-lean] | One uniform deterministic multitape machine has an exact full-product upper bound `n(1+log n)^(1/2+o(1))` and linear visited cells. The logarithmic lower bound, even for the low bits, assumes Weak ETH. The infimum `1/2` does not establish attainment. This manuscript is linked from two families, not two independent results. | Preserve fixed-width, wide and exact-integer contracts. Tape movement is not CPU cache or SIMD. Test exact arithmetic only on a matching workload against mature controls; no implicit bigint allocation or ABI change. |
| [380: strongly polynomial LP][lp], Theorem 1, and [Lean coverage][lp-lean] | Manuscript claims an exact scalar-operation bound for arbitrary real input, plus rational bit-length bounds. The formalization catalogue describes rational RAM programs and feasible points, primal/dual optima, unbounded rays and Farkas certificates. The companion's superpolynomial graph-diameter examples are not lower bounds for all algorithms. | First borrow the **witness language**: exact weighted premises with declared support and checked arithmetic. Test beyond differences only after identifying a missed recurring case. Do not put a general LP engine in everyday compilation. |

Two catalogue controls expose the highest-risk proof claim error.
[Family 103][logspace-lean] matches an equality of deterministic and randomized
language classes; its target does not establish the manuscript's actual
compiler or numerical bounds. [Family 197][kaplansky-lean] describes a finitely
presented group with an element of odd prime order, not the
[torsion-free headline's group][kaplansky-paper]; the related theorem is not a
check of that claim. A Vive receipt should identify the exact statement, the
artifact being justified, and explicit claims left outside it.

## Recent lab and programming-language work

| Primary source and scope | Lesson to use | Boundary not to copy |
| --- | --- | --- |
| [Google AlphaProof Code][alpha], Sections 2, 4-6 | Freeze the approved statement and its definition closure, put proof writers behind the gate, and demand valid executions and intentional wrong versions. Keep a named interface to environment assumptions. | The reported AArch64 Linux ELF proof is for specific one-to-one operations, models and assumptions; not all Signal, platforms, side channels, or a proof of Vive or Clang. Mutant-trace refutations are not blanket mutant proofs. |
| [CompCert4Lean][compcert], introduction and evaluation | Audit semantics and theorem statements before parallelizing proofs; divide by dependencies and reuse stable pass interfaces. Authors report 4,908 obligations for the typed CompCert C-to-x86-64 core, then matched Astra optimization campaigns. | Published performance applies to those programs, hosts and baselines. A successful port does not verify arbitrary C parsing, linking, OS calls or Vive's generated C. |
| [R2C2][r2c2], introduction and evaluation | Prove representation bridges once, then validate the per-program refinement against a common observation. Their abstract reports 486 of 519 proven and three counterexamples. Transfer the observation seam before adopting a backend. | LLVM/Vellvm claims with library models do not establish C-source, Rust-source or native ABI equivalence. The unclassified remainder is not a pass. |
| [Axon][axon], Sections 1-2 and evaluation | An untrusted optimizer may emit a certificate consumed by a small verified checker; different stages can use direct proofs, validation or tests. Stay explicit about front/back rendering gaps. | Proofs against a model do not eliminate independent specification, boundary and performance tests. Do not reuse its semantics wholesale. |
| [AWS/Case Western EasyProver and Aegis][easyprover], Sections 3-4 | Isolate proof attempts; verify proofs and refutations against frozen statements. Their harder extracted program cohort reports 1,054 proofs among 2,000 sampled statements within 30 minutes per statement; preserve `unknown` and report the denominator. | Differential Rust/Lean observations are separate from theorems about extracted Lean code. Use local held-out Vive cases, not saturated math scores or generated labels as business intent. |
| [Anthropic Fermat formalization][fermat], [November rerun][fermat-rerun] and [VP/VNP artifact][anthropic-vp] | The first FLT run used a statement dependency DAG and separate proof files. The rerun supplied 60 statements to 1,000 agents and used a grader after submission; it was not an unaided reproduction of the theorem from a blank file. The VP/VNP artifact separates Lean checks, Comparator/nanoda and mathematical review. | The VP/VNP authors report no mathematician checked the proof. Arithmetic VP/VNP is not Boolean P vs NP. No import of millions of Lean lines; much smaller campaigns should use fixed reviewed milestones before paying for parallel search. |
| [Anthropic C compiler experiment][anthropic-c] | Independent tests, terse failure output, reproducible cases and explicit concurrency ownership kept a long coding run useful. Preserve a cheap local, deterministic checker that can falsify claims. | A reported Linux build is not conformance or verified compilation. Parallel session count is not authoring productivity. |
| [Anthropic Messages migration][anthropic-rust] and [FlashProve][flashprove] | The migration reports roughly 98% of tests passing while only about a quarter of compared inputs matched production, and more than 100 weakened ported assertions. FlashProve distinguishes its formal protocol/Lean verifier from the independently implemented fast C++ verifier. | Shadow agreement and tests are finite evidence. A verified slow path cannot certify a separately implemented fast path by name. Reuse only the evidence discipline; no cryptographic dependency or new production workload. |
| [Mistral Leanstral 1.5][leanstral] and [LeanDojo][leandojo] | A lower-cost prover and retrieved premises are reasonable controls for optional research; mixed proof/refutation outcomes and proof context budgets matter. | Do not compare lab-reported pass rates at different budgets or require a model, hosted retrieval or a particular provider for ordinary compilation. |
| [Type-constrained generation][typegen], [Alive2][alive2], [Aeneas][aeneas] | Compare grammar, type and semantic feedback separately. Bound validation of an optimization and retain its original execution. Translate only the part of a memory/resource model whose correspondence is demonstrated. | Simply typed or TypeScript evidence does not cover Vive custody or both exits. Alive2 unrolling is bounded. Rust extraction is not a Vive ownership proof. |

## Implementation plan

Keep implementation and authority where they are: Surface resolves syntax and
its contracts; Core checks the resulting graph, including success and refusal;
Reference and native observations remain separate; the host takes only the
admitted ABI and grants. Root `./vive`'s Python numeric prototype and the
[independent Lean 4.35 model](../vive/19-lean-core.md) are separate controls.
Core is pinned to [Lean 4.19](../../core/lean-toolchain). Do not silently change
that pin or add Mathlib to build or runtime. The [Lean 4.35 release][lean-435]
provides `lake comparator`, `lake check` and experimental `vcgen`; evaluate a
small offline sidecar or a checked export only if it can describe the same
frozen definitions faithfully. The independent model's `propext`-only policy
must not widen to the Core audit's standard-axiom allowlist.

### P0 - Freeze a useful obligation before writing a proof

**Joint contract planning, offline first.** Take one legal success-only bounds
rewrite from [Core optimizer replay](../../core/tools/optimizer.md), then add
one real failure that an under-specified proof might wrongly permit. A good pair
is a complete short record read/write and the same operation refusing after its
first byte/field write. Freeze the precondition, exact expected behavior, model
and trusted definition closure independently of the solver/agent. Publish
ordinary control, accepted example, concrete refusal example and negative
mutations in separate inputs. Reuse [Core `Audit.lean`](../../core/Audit.lean);
it audits transitive axioms, not fixed statements or source equivalence. Add a
**statement and definition** comparison to complement it, not another checker
for existing admission.

Surface can start alongside the Core pilot with the
[`intermediate` signed case](../../surface/tests/numeric/signed/source.vive).
For every admissible `Small = -3..3` input, `(x+3)-3` must return `x` only for
`x <= 0`; the positive cases trap at the first addition and publish no scalar.
`x = 0` falsifies an always-trap implementation; `x = 1` falsifies folding to
`return x`, even if Reference and native agree with each other. Enumerating the
seven inputs is an exhaustive test for that pinned fragment, not a general
lowering theorem. For a proof, bind the proposition to actual freshly lowered
Core, with the `word` carrier interpreted as its signed domain, not just to a
mathematical model of the intended Surface expression.

Make one reachable positive and one reachable refusal witness mandatory, and
demonstrate that a false theorem, a vacuous strengthened precondition, a changed
transitive definition and an added axiom are all detected by the appropriate
check. A hash records a frozen input identity; it cannot establish meaning or
substitute for review. Bind target/profile, compiler and theorem identities and
the premise-to-source relation. Store minimal validated witnesses and explicit
`proved`, `refuted`, `unknown`, and `unsupported` results distinct from ordinary
program `ok` / `err` and from host or raw machine faults. Never give an agent's
`accepted` label authority. Run a closed proof under a nonprivileged checker
with pinned dependencies and a trust/sandbox policy, not arbitrary Lean imports
in the product compiler.

### P1 - Certify one existing Core optimization boundary

**Core, with Jeff's team.** Start with the typed-byte bounds/record fast path
already described by [VC-016](../../core/spec/SPEC.md#vc-016). First determine
whether the existing [difference plan](../../core/Vive/Core/Difference/Plan.lean)
and [Reference theorem](../../core/Vive/Core/Difference/Reference.lean) already
supply the entire requested case. If they do, expose/reuse the existing evidence;
if not, characterize the gap rather than building a second bounds solver.
Certify the equality of the guard decision at a selected instruction: all
relevant predecessor edges, SSA values and the **actual descriptor extent** on
that edge. Preserve the same worker's control/return observations, caller bytes
and output sentinels on both outcomes. The first candidate is a statically
proven full-fit fast path; the short path stays as today. One success edge does
not justify erasing another edge's check. First proof target is the modeled Core
relation, with separate saved C/Clang observations. Do not claim a general
source/native theorem.

Use the existing [`scatter`/`put_record` case](../../core/tests/integration/typed_lanes/maps.vive)
as a concrete three-way discriminator. With one source byte `07`, fill the
destination with `ad`. Seven destination bytes must refuse before the call
and leave all bytes unchanged. Eight bytes with `reject = 7` must refuse after
writing `00 07` at offsets 4-5, leaving byte 1 unchanged. Eight bytes with
`reject = 8` must succeed and also write `07` at offset 1. The tiny case is a
semantic control, not proof of grouped-path selection; inspect the actual
plan and use the [33-record fixture](../../core/tests/integration/typed_lanes/map_windows.py)
for a refusal within a group. A useful smaller proof can cover only the first
uncommitted iteration and ordered effects; it need not justify the whole pass.

Try source guard mutation, stale descriptor, reused slot with new SSA value,
wrapped input arithmetic, and an `err` path that has changed exactly one field.
Replay a fixed independent oracle at lengths 0, just before each access, exact
fit and one beyond, with MAX-adjacent scalar cases where representable. Compare
Reference, pass-off, pass-on, C at `-O0` and `-O2`; stop on any lost prefix,
wrong exit, changed sentinel or newly accepted unsupported operation. Overflow
facts for mathematical integers do not automatically apply to mod-`2^w` values;
checked intermediate refusal cannot be canceled by an algebraic rewrite.
Bound certificate bytes, rewrite time and checking memory. Optional timeout or
failure keeps the ordinary guarded operation; missing **required** admission
evidence rejects. Match signed and unsigned or loop cases only in later cohorts.

If real misses justify it, test a nonnegative exact linear combination of a
small set of affine inequalities as an optional candidate proof. Verify the
combination and side conditions with bounded work; signed conversion, bit widths,
branch dominance and alias/effect checks remain independent. Never trust an LP
solver's floating result or `unsat` bit. Prefer the existing cheap interval or
difference proof whenever it suffices. Compare certificate construction and
validation separately, on identical workloads and fallback behavior.

### P2 - Give Surface agents less context, not less responsibility

**Surface, with Shahzad's team.** Start in the existing
[context and checked editor](../../surface/EDITING.md), with
[authored-origin correspondence](authored-origin-correspondence.md). Extend one
read-only diagnostic experiment, not the language. Present a short originating
span, stable contract ID, selected callee or owner identity, exact transition on
both exits, and local blockers with an expansion path. A renderer may group
repeated premises; it may not hide a finalizer, capability or an outcome. Bind
any offered edit to checked source, imports/provider closure, profile and tool
revision in its actual supported scope. Explain if analysis is unavailable. A
Surface-only edit success remains distinct from Core admission and behavior tests.

The [historical repair cohort](../../surface/authoring/agent-pilot/repairs/README.md)
used 290 versus 360 final-source tokens (Surface versus Core) but 20,574 versus
19,452 provider tokens. Six accepted repairs per side do not make cheaper syntax
a reasonable inference. First keep syntax fixed and vary only feedback for
fresh missing-terminator, read-only-to-writer and stale-provider edit cases.
Reject rewriting a valid neighboring statement, converting a read-only formal
to `edit`, or applying any change to a stale file. Then hold the winning
feedback fixed while varying source spelling or the structured edit.

Compare these three representations over identical semantics and facts:

1. Ordinary explicit source and the current checker/context commands.
2. A **proposal-only Surface pattern** that reuses the existing explicit arm or
   `?` semantics when all forwarded payload types, modes, nominal identities,
   associated origins and terminal duties match. Canonically expand before Core.
3. A revision-bound structured body edit returning an explicit patch for review,
   not an editor that guesses the correct policy or writes on mere inspection.

The first syntax experiment targets mechanical forwarding of an identical
scalar refusal payload while the success arm does useful work. Compare an
explicit `match` with `Err(e) => return Err(e);` against a
[checked `?` expression](../../surface/spec/SPEC.md#s-result-005) such as
`return Ok(normalize(read(input)?));`, with an identical error type. These
are expression sketches, not a new grammar. Include the existing refutable
local as a control if it can express the same policy. Direct `=> return`
is already qualified (S-OUTCOME-014); first check admission of each complete
example in the same profile.
If a result needs recovery, different error types or a custody decision, use
explicit arms. If two same-typed owners can be forwarded, require an explicit
choice. An ambiguous provider, changed effect order, consumed owner on refusal,
unknown external completion, wrong finalizer or stale snapshot must not become
an accepted shorthand. Keep malformed edits diagnosable, never runnable.
Potential result only if common: one compact canonical Surface spelling. The
required contract, Core graph and ABI stay unchanged in this experiment.

Keep ownership out of the first scalar spelling change but use the
[count-four histories](../../surface/tests/resources/count-four/CASES.json) for
the separate diagnostic experiment. A read refusal carrying zero must close
`D,C,B,A` once each even when cleanup reports other errors, then publish
`[1,0]`. A guard trap publishes no words, with the same closure order. Preserve exact
per-producer nominal/finalizer origin on both exits, not just the shared carrier
or a physical slot mask. Test authored source diagnosis, Reference custody and
native provider events separately. The normal checked graph is still the only
admission authority.

### P3 - Spend proof-search budget where a checker can judge it

After P0/P1 define one reusable packet per obligation: source/tool/target pins,
contract and model IDs, reviewed premises, selected statement, dependencies,
independent oracle, checker/deadline/axiom policy, result and exact provenance.
A changed premise invalidates every dependent acceptance, even if the compiler
artifact still parses. A workflow can schedule independent obligations as a DAG;
never collapse nominal owners or permit a circular proof because their shapes
match. Search or premise retrieval can be nondeterministic offline. Accepted
receipts and compiler selection are deterministic for the same inputs, policy
and limits; proving the wrong statement or timing out cannot bless code. Keep
ordinary compilation offline, model-free and with no new allocator/scheduler
roots. [VC-017](../../core/spec/SPEC.md#vc-017),
[VC-019](../../core/spec/SPEC.md#vc-019).

Pilot one fixed-budget contrast: single solver/agent vs independent proposal
and adversarial refutation with the same total tokens, calls, wall budget and
checker. Blind both to planted mistakes. Record accepted proofs, confirmed
counterexamples, unknowns, review time, proof compile/kernel time, CPU/RSS,
bytes, and failed attempts. No wins from rediscovering an already checked result
or changing the theorem. Cap soundness-check resource use even with malformed
or enormous certificates. Keep private raw receipts out of the repository.

## Promotion gates and spec placement

| Proposed gain | Existing contract surfaces | Evidence to promote; condition to stop |
| --- | --- | --- |
| Independent obligation comparison | [Surface VC-015](../../surface/spec/SPEC.md#vc-015), [Core VC-015](../../core/spec/SPEC.md#vc-015), VC-019 | Accept a positive witness and refuse all planted false, vacuous, changed-definition and axiom controls at the exact pins. If only the theorem's displayed text is compared, this is not ready. A build or implementation tool need not become normative. |
| Refusal-preserving rewrite | [Core VC-001](../../core/spec/SPEC.md#vc-001), [VC-003](../../core/spec/SPEC.md#vc-003), [VC-005](../../core/spec/SPEC.md#vc-005), [VC-016](../../core/spec/SPEC.md#vc-016) | Independent unchanged observable outcomes across the admitted tests and proof scope; compare pass budget and guard retention. Keep pass-off if evidence or workload benefit fails. A capability/backend change needs a separate decision. |
| Diagnostic context and forwarding | [Surface VC-003](../../surface/spec/SPEC.md#vc-003), [VC-004](../../surface/spec/SPEC.md#vc-004), [VC-012](../../surface/spec/SPEC.md#vc-012), [VC-018](../../surface/spec/SPEC.md#vc-018) | Preserve actual outcomes and ownership in pre-frozen rejection and repair examples. Preregister six development tasks, then held-out tasks and models under [Surface's token protocol](../../surface/TOKENS.md#study-protocol). Use equal factoring and APIs. Stop if safety, success or usefulness falls or gains vanish after setup/repair. |
| ABI, effects or native model extension | [Core VC-013](../../core/spec/SPEC.md#vc-013), [VC-015](../../core/spec/SPEC.md#vc-015), [VC-016](../../core/spec/SPEC.md#vc-016) | Defer beyond P0-P2: exact target, provider, histories, resource ownership, fault and cancellation paths must be modeled and checked at that boundary. Keep C rendering, C compiler and OS trusted unless the named artifact proof genuinely covers them. |

Count source, prompt, teaching, retrieved facts, proof work, tool output,
repairs, repeated attempts and failures. Report cost per accepted task and the
failure-inclusive denominator. Separate parser, Surface checking, Core admission,
independent behavior and model proof acceptance. The existing minimum 2x
source **and** whole-task gate, latency/RSS guardrails and DefraDB parity
requirements remain. Compare architecture and syntax independently; smaller
source or certificates do not predict native speed or deployment savings.

Use the [paired-spec workflow](../spec/README.md#a-change-to-either-language)
only once evidence selects a behavioral change. Keep existing VC/SF/RP IDs;
change both references, relevant manifest/grammar and independent accepted and
refused fixtures together; regenerate the HTML and preserve the SSH example.
If an experiment changes no observable rule, keep it in the owning tool or
research plan and record the unchanged companion contract. Do not change
`SPEC.md`, public grammar, ABI, crypto primitives, checker defaults or source
annotations in this research step. No paper claim is a sufficient reason to do so.

[google-release]: https://github.com/google-research/google-research/tree/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers
[factor]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/integer_factorization/paper.pdf
[dlog]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/discrete_logarithm/paper.pdf
[nash]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/bimatrix_nash_equilibrium/paper.pdf
[detfactor]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/deterministic_factoring_l34/paper.pdf
[logrank]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/logrank_conjecture/paper.pdf
[edge]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/edge_reconstruction/paper.pdf
[cogentic]: https://arxiv.org/abs/2609.40324
[compression]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/vc_sample_compression/Near_Quadratic_Sample_Compression.pdf
[prophet]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/subadditive_prophet_inequalities/Subadditive_Prophet_Inequalities.pdf
[fictitious]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/fictitious_play_convergence/Fictitious_Play_Convergence.pdf
[correlated]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/ce_convex_games/CE_in_Convex_Games.pdf
[openai]: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
[openai-history]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md
[openai-catalogue]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md#family-379
[openai-comparator]: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges
[eth-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/378.md
[valiant]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf
[logspace-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/103.md
[kaplansky-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/197.md
[kaplansky-paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Torsion-Free-Group-Algebra-That-Is-Not-Directly-Finite-October-4-2026/direct-finiteness.pdf
[tensor-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md
[tapes]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf
[tape-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/109.md
[lp]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf
[lp-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/380.md
[alpha]: https://google-deepmind.github.io/code-verification/
[compcert]: https://arxiv.org/html/2611.21084v1
[r2c2]: https://arxiv.org/html/2611.18036v1
[axon]: https://arxiv.org/html/2605.01660v3
[easyprover]: https://arxiv.org/html/2610.38174v1
[fermat]: https://www.anthropic.com/research/formalizing-fermats-last-theorem
[fermat-rerun]: https://claude.dev/blog/safely-scaling-multi-agent-teams-with-fable-5-2/
[anthropic-vp]: https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp
[anthropic-c]: https://www.anthropic.com/research/building-c-compiler
[anthropic-rust]: https://www.anthropic.com/research/migrating-api-to-rust
[flashprove]: https://www.anthropic.com/research/provable-inference
[leanstral]: https://mistral.ai/news/leanstral-1-5/
[leandojo]: https://arxiv.org/abs/2306.15626
[typegen]: https://arxiv.org/abs/2504.09246
[alive2]: https://dl.acm.org/doi/10.1145/3453483.3454030
[aeneas]: https://dl.acm.org/doi/10.1145/3547647
[lean-435]: https://lean-lang.org/doc/reference/latest/releases/v4.35.0/
