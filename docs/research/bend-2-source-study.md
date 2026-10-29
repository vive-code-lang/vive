# Bend 2: useful mechanisms and the boundaries Vive must retain

Source study · 2026-10-29 · research and proposed experiments

**Use Bend's separation of intent, checked evidence and erased execution as a
design precedent. Keep Vive's existing Core, resource contracts and optional
runtime architecture.** The most useful near-term work is stronger obligation
coverage, bounded checking and complete reachability accounting. A new dependent
type theory or mandatory CPU/GPU runtime would be a much larger commitment, with
no demonstrated Vive benefit yet.

This study pins [bendlang/bend at `9d514f3b`](https://github.com/bendlang/bend/tree/9d514f3bb0d77524fcaa652645c902e4524eb838),
whose CLI identifies version 2.0.39. It reviews selected compiler, checker,
kernel, runtime, effect, gate and benchmark paths plus recent history. **Bend 2
does not use the old Bend 1/HVM interaction-net evaluator.** Its runtime paper
explicitly makes that distinction. The website's performance and correctness
headlines are upstream claims, not results reproduced here.
[Runtime architecture](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/docs/BendRT/main.typ#L122-L145).

## What was actually checked

The [receiver and eight independently authored programs](../../experiments/bend-study/README.md)
run the original checker and compiler modules under Node 24.21.0, then execute
their generated C with Clang 18 and their generated JavaScript. They do not run
Bun's CLI gate, install Bend, contact its package service, run the Lean 4.34.0
kernel, audit the Lean axioms, or measure GPU/parallel throughput.
[Raw normalized receipts](results/bend-2-probes.json) retain exact source/tool
revisions, commands, outputs, dynamic dependencies and artifact sizes.

| Probe | Observed result |
| --- | --- |
| Constant scalar | Interpreter, native and JS return 42 |
| Add an unused proof and unused function | Generated C is byte-identical to scalar control |
| Pass an erased equality witness | Generated C is byte-identical to scalar control |
| Discard an affine token | Accepted; runtimes return 42 |
| Duplicate that token | Checker refuses multiple consumption |
| Recurse without a decreasing argument | Checker refuses the self-call |
| Fill a false equality with reflexivity | Checker refuses the proof |
| Construct an unbalanced `Array` | Checker accepts; mathematical interpreter returns `[1, 2, 3]`; native and JS fail-stop |

The last row reproduces an upstream documented representation limit. It is not a
newly discovered inconsistency in BendTT. It demonstrates why source admission,
mathematical evaluation and executable representation are separate obligations.
Five accepted sources produce ten native runs across two compiler profiles and
five JS runs; three other sources refuse during checking.
[Documented limits](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/WONTFIX.txt).

For the scalar program, an upstream-style O3 build is **45,200 bytes**; the
separately labeled Oz/section-GC/stripped build is **35,552 bytes**. Both depend on
`libm.so.6` and `libc.so.6`. The C control that only prints 42 is 15,472/14,440
bytes under the corresponding profiles. That control lacks Bend's runtime
capabilities: this is an output-only size attribution, **not** language parity,
a Vive comparison, or complete deployment accounting. The emitted scalar C is
79,939 bytes. GNU `size` reports 99,552/99,424 BSS bytes, which are not bytes
stored in the executable. No startup/RSS result follows from these figures.

Single load/check/emission/build durations are retained as diagnostics. They are
not a performance benchmark: Node differs from Bend's supported Bun driver,
there are no balanced repetitions, and imported-module caches are uncontrolled.

## 1. Make intent independent of the implementation

Bend gives laws and proofs separate roles. `LAWS.bend` states properties;
`PROOF.bend` imports it and fills those declarations. The CLI refuses a paired
proof file that omits the adjacent law file, checks unfinished holes and traces
unsafe/foreign dependencies before its verdict. This is stronger than relying on
an instruction in an agent context file alone.
[CLI loading and verdict](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/main.ts#L906-L1070).

The history exposes an additional lesson. Commit
[`6a1f782a`](https://github.com/bendlang/bend/commit/6a1f782a56cf89988cad0fa03c81927aa3c31dcc)
moves sorting/summing specification predicates into separate `SPEC.bend` files.
A proof that calls a predicate defined beside editable implementation code can
remain valid after the predicate is weakened. Merely keeping the *law expression*
unchanged does not preserve the intended property if its dependencies change.

**Vive application:** extend the existing VC/SF/RP contracts and independent
oracles with a reviewed obligation closure: statement, specification predicates,
assumptions, implementation/translation relation and proof/test evidence. Track
missing, weakened, unsupported and unchanged obligations separately. A changed
implementation must not pass because an agent removed an obligation, edited the
oracle or proved a vacuous substitute. Do not create a second master guarantee
catalogue or claim arbitrary user intent is formally captured.

This first belongs in S1/G0 and S4/G3 tooling, using existing contract IDs. An
application law syntax can follow later if whole-agent cost justifies it.

## 2. Use a fast checker and a smaller evidence checker deliberately

Bend's TypeScript checker elaborates typed terms. `safe.ts` translates those
terms to a smaller BendTT language; `--verdict` asks its Lean-derived executable
to check the translation. The formal file contains checker soundness, subject
reduction, progress, termination, consistency and an adequacy theorem for equality
proofs. We source-inspected their statements and final proofs; we did not rebuild
or independently audit them in this study.
[Kernel and theorem statements](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/bendtt.lean#L1725-L1762),
[final assembly](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/bendtt.lean#L4013-L4043).

The boundary matters. The Surface-to-BendTT translation is not proved. Opaque
definitions can be represented by checked models; adequacy is about the kernel
theory, where those models give opaque definitions meaning. It does not establish
that the corresponding C intrinsic, effect or runtime implements that model.
Out-of-scope translations make `--verdict` fail rather than certify a partial
program. The guide explicitly calls out the unproved translation.
[Elaborator scope](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/safe.ts#L1-L45),
[model selection](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/safe.ts#L425-L455),
[guide](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/guide/GUIDE.md#L319-L332).

**Vive application:** pursue small checked certificates or translation validation
for named Surface-to-Core rules, reusing Core's existing checked boundary and
the [earlier validation plan](agent-authoring-and-deployment.md#follow-up-validate-the-translation-not-just-its-endpoints).
Bind evidence to the *intended* statement, typed roles, both custody exits,
representation and assumptions. Rechecking a well-typed target statement alone
does not show it is the intended translation. Preserve independent native tests
for overflow, invalid provider words, traps, cleanup and ABI observations.

Optional optimization may fall back when its certificate is unavailable. A
required safety or semantic obligation must reject; it cannot silently fall
back to an unchecked implementation. No new proof backend is selected here.

## 3. Keep proof cost out of deployed programs

Bend distinguishes erased, affine and reusable quantities. Types and erased
arguments disappear from emitted execution; reusable data can incur reference
counting. Our two proof probes demonstrate exact C erasure for their bounded
cases, not a general compiler-erasure theorem.
[Quantities](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/guide/GUIDE.md#L198-L225).

**Vive application:** keep evidence in compile-time side artifacts and erase it
before representation/code generation. A future proof-only change should leave
the selected native implementation unchanged when its executable behavior and
ABI are unchanged. Add a paired artifact check for representative rules. Proof
checking may cost development time; it must not silently pull Lean, a solver,
reflection tables or a proof interpreter into a deployed kernel.

Erasure is permitted only for evidence and genuinely non-executable metadata.
Dropping an owner, cleanup duty, runtime domain check or device-completion receipt
is not proof erasure.

## 4. Bound checking rather than promise constant-time checking

Bend avoids broad inference, uses explicit annotations and checks recursion by
left-to-right structural descent. Conversion first compares with definitions
rigid, then unfolds if necessary; identical terms can avoid expensive evaluation.
It bounds template key growth/depth and compiler unfolding. Its own limits still
acknowledge exponential conversion and machine-stack overflow on some inputs.
[Conversion fast path](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/bend.ts#L3101-L3137),
[template bounds](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/bend.ts#L3783-L3821).

The published checker pins compare their own generated workloads and hardware.
The generator runs Bend's normal TypeScript driver, not the extra `--verdict`
kernel pass. They therefore do not establish an end-to-end proof-kernel advantage
over Lean, nor a Vive speedup.
[Benchmark commands](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/docs/gen_pins.ts#L297-L315).

**Vive application:** preserve domain-directed local inference and explicit
boundaries. Explore syntax/identity fast paths, compact typed goals and reusable
checked summaries without requiring Bend's annotation volume. Set deterministic
work budgets for inference, unfolding, generics, generated cleanup and optional
proof search. Distinguish invalid, unresolved, out-of-scope, budget exhausted and
tool failure. None is an acceptance shortcut. Measure cold/warm check, body edit,
private dependency edit and public contract edit separately, including CPU/RSS
and total agent repair/context tokens.

Totality is appropriate for a proof island; requiring every server or effectful
program to terminate would constrain Vive's systems goals. Bend's unusual
live/dead theory and `Type : Type` are not a proposed replacement for Lean/Core.

## 5. Attribute every retained root before adding a runtime

Bend compiles reachable segments and separates CPU/GPU reachability. Foreign
effect source can contribute constructor and function roots. Its history includes
[`6b83429`](https://github.com/bendlang/bend/commit/6b8342992407933915bdb2d002137d9a091f0fe8), which fixes effect-source
constructor IDs failing to bring in their families. The lesson is that a source
call graph alone may miss callback, effect-registration and representation roots.
[Reachability and effect loading](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/comp.ts#L2876-L3048).

The runtime remains a substantial template even for our constant scalar. Its
CPU path initially reserves 8 GiB of virtual address space and manages its own
heap; that is a source observation, **not** a measured RSS requirement. GPU
builds can embed generated source and add compiler libraries and a `.gpu`
artifact. Count those pieces when comparing deployments.
[Runtime setup](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/comp.ts#L5425-L5460),
[build selection](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/main.ts#L475-L512).

**Vive application:** add a retained-root explanation over the existing checked
export/dependency graph: why a function, disposer, descriptor, foreign adapter,
callback, diagnostic or scheduler survives. Compare leaf, sequential, CPU-task
and GPU bundles separately. Pure kernels should retain no scheduler, event loop,
GPU source/compiler or unused proof machinery. Complete size includes dependent
libraries and sidecars, not just the main ELF.

Core's `fc58e3d2` handoff already collects reachable fault sites directly from the
checked CFG. This proposal extends *attribution and tests* around existing work;
it is not a claim that Core lacks reachability or needs another C-text scanner.

## 6. Share representations selectively; measure specialization

Bend flattens suitable closed, nonrecursive datatype layouts into words. Arrays,
recursive/self-entering shapes and open representations can use boxes. Usage
analysis inserts sharing only where required, and borrowing analysis can avoid
count traffic for read-only calls. Freed unique nodes can supply storage to later
constructors, with a check that static storage is not reused.
[Layouts](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/comp.ts#L944-L1007),
[usage and reuse](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/comp.ts#L1080-L1100),
[borrow/share design](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/docs/BendRT/main.typ#L193-L217).

**Vive application:** continue existing S5/S6 work on closed layouts, borrowed
views and descriptor-shared bodies. Compare tag+union/scalarized, boxed/shared
and specialized variants under one semantic corpus. Budget code growth and
compiler work as well as useful runtime cost. Do not adopt Bend's 64-bit tagged
word, 48-bit natural cap, 24-bit count limit or flat-Array assumptions as universal
Vive representations. Defra/FFmpeg's U64/F64 and host ABI needs remain separate.

Reuse must follow actual custody and access facts. No mutable loan, pending I/O
target, delayed receipt or independently live alias may still reference reused
storage. This connects to the [Nuclei operation study](async-operation-contracts.md),
not just local reference counting.

Backend arithmetic must also preserve facts used by types and control flow.
Bend documents JS/C differences in F32 NaN payloads and decimal ties; the NaN-bit
case can even choose a different dependent branch. These are source-reported
limits, not floating-point tests run here. Vive should reuse its existing IEEE
work and independently test signed zero, NaNs, bitcasts, rounding, overflow and
endianness across each admitted backend. Approximate numeric agreement is not
enough when a bit-level fact controls ownership or a domain guard.

A useful optimization experiment is to prove a range once at its real boundary
and reuse that fact to remove redundant internal checks. It must retain the
boundary check and every required ordinary/trap outcome. A Surface prototype's
declared range alone is not proof that an opaque provider honors it: the
malformed-finalizer test is a concrete guard against that mistake. No check is
removed by this research.

## 7. Preserve refusal and partial effects during optimization

Bend hoists a common constructor allocation out of compatible match arms. Its
allocation exhaustion policy is fail-stop. Vive's current profiles observe
ordinary allocation refusal, retained owners, output sentinels and partial
effects. Hoisting or reusing an allocation is therefore not automatically a
valid Vive transformation.
[Hoisting implementation](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/comp.ts#L2838-L2868),
[allocation policy](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/WONTFIX.txt).

**Vive application:** require the chosen profile's allocation/error observation
contract before moving work. Independently test denial at each attempt, branch
entry, consuming refusal, primary/cleanup precedence and visible write prefixes.
An optimization that only preserves successful values is insufficient. Keep
physical effect traces distinct from pure scripted models and exact cleanup
orders distinct from eventual reclamation.

The latest Bend history also uses selective out-of-line F32 workers to prevent
bad host vectorization, after an earlier heuristic changed which workers were
outlined. This is a useful *experiment pattern*: inspect generated machine code
and compare inline/out-of-line/grain alternatives per workload. It is not a reason
to copy an emitted-source character threshold into Vive.
[Pinned follow-up](https://github.com/bendlang/bend/commit/9d514f3bb0d77524fcaa652645c902e4524eb838).

## 8. Separate pure parallel tasks from protocol progress

Bend's task cube alternates frontier growth and work phases, delivering children
into disjoint join slots with an atomic countdown. It avoids work stealing on
that path by trusting the programmer's roughly balanced split. The paper states
the balance promise is unverified; skew can lose parallelism. It also states its
C runtime is unverified and the paper's theorems stop at the calculus.
[Task/join design](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/docs/BendRT/main.typ#L369-L420),
[limits](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/docs/BendRT/main.typ#L616-L627).

**Vive application:** investigate an optional bounded fork/join library for pure
or explicitly disjoint work. Preserve ordinary Core execution and checked
worker-return custody. Compare sequential, fixed balanced partitioning and an
adaptive executor on balanced, skewed, tiny and failure-heavy inputs. Include
dispatch refusal, sequential fallback, join order, task cancellation and complete
runtime bytes. Reject/defer the executor if an existing scoped backend is better.
An unchecked balance estimate may guide optimization, never safety or liveness.

Pure data independence does not prove protocol progress. Core's latest board
witness shows two individually checked channel workers can block when their
send/receive order disagrees. Surface still needs exact identities, message kinds,
ordered effects and justified internal-loop behavior for any progress claim.
General deadlock freedom cannot be inferred from affine variables or a task cube.

## 9. Affine handles do not replace resource protocols

Our token probe is intentionally accepted when it is never used. Affine means
*at most once*, not exactly once, and cannot by itself require closing a file,
committing/aborting a transaction or draining an operation. Bend's opaque handles
prevent forging/reuse, but its guide permits dropping affine values. Foreign
close implementations are trusted host code; we did not test leaked OS handles.
[Affine semantics](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/guide/GUIDE.md#L198-L225),
[file close](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/effs/file_close.c).

Bend's timed IO race does not cancel the losing operation. This reinforces the
existing Vive distinction between observer timeout, task termination, target
completion and receipt retirement. Do not infer safe buffer reuse or successful
remote work from any one of them.
[IO semantics](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/guide/GUIDE.md#L350-L412).

**Vive application:** retain all RP profiles, including SSH, plus explicit
consumption on *each* ordinary exit. The failure-scope pilot must distinguish a
call consuming on both exits from one returning the owner on refusal. Add the
Core-reviewed malformed finalizer-error and explicit `return Err(e)` rows before
implementation. No implicit cleanup of an owner-carrying refusal is justified by
Bend's affine discipline.

## 10. Make caches and evidence publication transactional

Recent Bend commit
[`5c4d23e`](https://github.com/bendlang/bend/commit/5c4d23e222d42658599674228c2bb236c9308334)
builds each kernel in its own directory and renames the completed executable into
the cache. Its key includes kernel source and Lean version. The runner requires
both the expected exit and exact success output; it distinguishes infrastructure
failure from rejected evidence. These are concrete lessons from concurrent builds
and incomplete-output problems, not just language features.
[Kernel build and verdict transport](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/bend2/safe.ts#L1670-L1770).

**Vive application:** exercise existing and future build/context/proof caches with
simultaneous writers, interrupted builds, truncated replies, stale dependencies,
wrong tool/target/configuration and renamed source roots. Publish only complete
checked artifacts. Proof freshness needs relevant implementation/specification
dependencies, not just an unchanged public API fingerprint. Cache identity is not
a proof and no new repository source-hash policy is adopted by this study.

Bend's source-token caps also deserve a narrow interpretation: they constrain
maintainer/agent context, not executable size. Its own gate pins the tokenizer
because versions changed the count. Vive should measure retrieval and whole-task
tokens with pinned tokenizers, while preserving clear module boundaries. Jeff's
recent import-splitting work already improves incremental rebuild cost. A hard
monolithic file cap or code golf would not establish better agent outcomes.
[Repository gate](https://github.com/bendlang/bend/blob/9d514f3bb0d77524fcaa652645c902e4524eb838/gates/repo.ts).

## Reuse decisions and executable follow-up

| Upstream component | Useful role for Vive now | Limit before production reuse |
| --- | --- | --- |
| Bend checker/compiler | Independent research control for selected pure programs, as exercised here | Semantics must be matched; its proof gate is a separate operation, and its native library export target is pending |
| BendTT kernel/elaborator | Prior art for a small evidence checker and scope reporting | No proved Vive translation; adding it would add another theory/toolchain rather than close our current bridge automatically |
| Bend runtime | Executor/representation control in an isolated future experiment | Mandatory heap/task machinery, platform constraints and different resource/refusal semantics; no deployment win established |
| Laws/spec/proof gates and typed goals | Adapt the workflow using current Vive contracts, tests and Lean tools first | Maintain independent intent and dependency coverage; no new language syntax or verification command is implemented here |
| Repository/token and performance gates | Pin tokenizers, scope outcomes and preserve diagnostic/measurement provenance | Do not copy monolithic caps or treat one workload/hardware chart as a general result |

Profile total edit-to-result latency before optimizing one stage. A faster
Surface checker cannot remove time spent in Core builds, C optimization, linking
or tool startup. Keep those phases visible rather than claiming a check-only win
as a full compile-time improvement.

| Candidate | Place in the existing plan | Independent proceed/defer gate |
| --- | --- | --- |
| Reviewed obligation closure and coverage report | S1/G0, S4/G3 | Deleted/weakened/vacuous/import-changed obligations cannot silently pass; retain native semantic witnesses |
| Proof-only erasure and scoped translation certificates | S2, S5/G4–G5 | Original statement/roles/exits preserved; proof-only edits preserve selected native artifacts; no proof runtime retained |
| Local checker fast paths and deterministic work budgets | S3/G2, S4/G3 | Same admissions/diagnostics; cold/warm/private/public edit CPU/RSS and full-agent costs beat controls |
| Retained-root explanations and separate runtime profiles | S6/G3–G5 | Dead effects/callbacks/disposers cannot be omitted incorrectly; no scheduler/GPU roots in leaf profile; complete bytes reported |
| Closed-layout/share/borrow/reuse experiments | S5–S6 | Independent both-exit custody, alias, denial, trap and partial-effect tests; code-size/compile-time/runtime budgets all reported |
| Optional balanced pure fork/join backend | S5–S6 after contracts | Beats sequential and existing scoped controls on suitable work; skew/tiny/refusal cases retain correct fallback and bounded costs |
| Transactional cache/evidence publication | S4/G3 | Concurrent/interrupted/stale/truncated/wrong-tool controls refuse or rebuild; never certify partial output |

These extend the existing REQ/G/B and SF/RP work; they are not a new feature
catalogue. Keep the minimum 2× Surface/Core whole-agent gate and continue beyond
local wins. The present stored-owner inventory does not pass it.

**Do not adopt now:** Bend as Vive's backend, its entire type theory, a universal
tagged-word ABI, mandatory shared-heap/task-cube runtime, unchecked allocation
hoisting, automatic OS cancellation or a claim that proofs eliminate all bugs.
Bend lists a native library export target and U64/F64 as future work at this pin,
so it is not a demonstrated drop-in implementation for Vive's current host-facing
word/float workloads. Apache 2.0 source is a possible future reuse input with its
notices preserved, not an automatic reason to vendor a dependency.

No Surface/Core semantics, grammar, ABI or public admission changes in this study.
Both specifications and compatibility contracts remain as published; Core retains
their ownership. Any experiment that changes them requires a coordinated paired
review. Next prioritize the bounded failure-scope behavior gate and obligation
coverage work; optional proof/runtime/backend work follows its own evidence.
