# Core loop optimizer

To debug a missed transformation, inspect the selected worker and target first, then compare the checked execution with the generated worker. The [optimizer workflow](../tools/optimizer.md) covers pass isolation and replay. Compiler planning time, downstream compilation and native runtime are separate measurements.

Core plans loops on the final checked SSA graph. An ordered loop, a grouped byte operation and a tiled nest compete for the same source instructions. The worker planner selects regions for each frame and optimization goal using the outputs visible on each exit. Native lowering renders the selected regions and their fallback edges. C and Rust callers enter the same workers. The checked interpreter supplies the original execution. [Optimizer pipeline](../Vive/Core/Optimize/Pipeline.lean)

```text
checked procedures after scalar, access and call specialization
        │
        ├─ discover headers, nesting and labeled SSA edges
        ├─ derive recurrences, entry spans, memory effects and call inputs
        ▼
   plans for each region and its children
        │   ordered operations · lane groups · collection probes · affine schedules
        ▼
   select compatible regions for the target, ABI and optimization goal
        ▼
   C worker variants and native target conditions
        └─ C entry or thin Rust binding
```

## From a checked graph to a schedule

| Stage | What crosses the boundary |
|---|---|
| Discovery | `Loops.discover` builds the natural loop forest from dominance and the actual success, refusal and call-preflight edges. A region contains its header, latches, entries, exits and children. Each continuation retains the original SSA edge arguments. Irreducible cycles keep their checked control flow. |
| Scalar and memory analysis | `Loops.analyze` uses header arguments to identify induction variables, strides, initial values and trip relations. `EntrySpan` combines original entry guards with extent and difference facts. A proof on every original path can remove a check in the scalar body. A caller literal or a fitted span available under a guard applies only inside that version. |
| Calls and storage | Effects identify backing objects, view windows, writes, descriptor changes and observable exits. A private checked callee can contribute bounds, table accesses or a scalar mapper. An unknown effect prevents moving work across that operation. A guarded collection lookup can prove the directory address. It still checks that the linked cell is in range and occupied. |
| Candidate construction | `Loops.plan` attaches the ordered, grouped, affine and site-specific recipes to the same checked procedure. Each offer identifies the original PCs it consumes, its typed payload, supported targets, guard/setup cost, estimated work saved and generated code growth. |
| Selection | `Loops.choose` uses weighted interval selection over canonical loop ranks. An outer plan competes with the sum of its best disjoint children. The size goal prefers smaller bodies. The speed goal credits eliminated work and charges setup. A budget limits cloning. Diagnostics distinguish target, ABI availability, cost, growth and overlap. |
| Lowering | C emission and inspection consume the same winning recipe, including its selected lane width, certified operations and continuations. Rust bindings use these native selections. Scalar tails, failed entry guards and checked refusals return to original continuations. Backedges entering an existing scalar fallback skip the speculative entry guard. |

[Loop regions](../Vive/Core/Optimize/Loops/Info.lean) · [Recurrences and spans](../Vive/Core/Optimize/Loops/Facts.lean) · [Original-path entry bounds](../Vive/Core/Optimize/Loops/EntrySpan.lean) · [Call access summaries](../Vive/Core/Optimize/Loops/AccessSummary.lean) · [Typed recipes](../Vive/Core/Optimize/Loops/Implementation.lean) · [Plans](../Vive/Core/Optimize/Loops/Plan.lean) · [Selection](../Vive/Core/Optimize/Loops/Select.lean) · [Worker planning](../Vive/Core/Optimize/Workers.lean)

### When a check can disappear

Access simplification keeps the refusal edge on each remaining memory operation. After call specialization, the [bounds validator](../Vive/Core/Optimize/Elision.lean) checks each proposed removal against the worker's current instruction and entry conditions. It replays loop entries without assuming the scheduler's branch decisions and checks incoming byte extents at every call. Ordered schedules must guard each reconstructed stream. Affine schedules must cover the accesses of the transformed point program. A failed proof keeps the checked operation or declines the schedule.

The [native access selector](../Vive/Core/Native/GuardedAccess.lean) compares the emitted storage kind, view, index and entire logical width with the validated site. A narrower physical read keeps the original width for refusal. A byte store still checks the value when necessary.

The [worker proof](../Vive/Core/Native/BoundsProof.lean) follows the table from `Lowering.prepare` through worker selection. For each omitted read or store, it proves that the unsigned index plus the full width fits the current descriptor on every covered visit. This includes an external call that refuses and a loop that later exits early. [Incoming extents](../Vive/Core/Optimize/Loops/IncomingProof.lean) account for every call, repeated argument and subview. [Direct worker calls](../Vive/Core/Native/CallBoundsProof.lean) establish the specialized entry conditions from the caller’s own frame.

Which facts the proof needs depends on how the worker ran.

| Path | Evidence used at the access |
|---|---|
| Ordinary or specialized worker | [Inspection](../Vive/Core/Native/Bounds.lean) resolves each concrete worker and checks arity and retained inputs. For an external provider it lists the retained positions and [per-exit guarantees](../Vive/Core/Optimize/ReturnBoundsProof.lean) used by the proof. Staged by-value replies establish some of these obligations. Other linked promises must hold at the provider boundary. |
| Guarded copy or shared scalar body | The [guarded proofs](../Vive/Core/Native/GuardedBounds.lean) use the original comparison, the tested extent and the actual path to the access. A loop can use a stable branch or call a helper that [leaves its descriptor intact](../Vive/Core/Optimize/Elision/StreamCalls.lean) on the continuing exit. A payload write can preserve the extent. A replaced provider cannot inherit that proof. Every outside edge to a shared body must refresh its guard. For an ordered stream the wrapping cursor equals the source index on each lap. |
| Reordered point or packed transpose | The [point checker](../Vive/Core/Optimize/Loops/Affine/Point.lean) and renderer use the same instruction and counter order. The [proof](../Vive/Core/Optimize/Loops/Affine/PointProof.lean) covers nested iterations, packed transfers and scalar fringes under the tested rectangle. |
| Hash directory | The [directory proof](../Vive/Core/Native/StorageBounds.lean) follows the borrowed fields, the mask and successful cell lookups. The geometry test covers directory reads. A [second proof](../Vive/Core/Optimize/Loops/Storage/CarryProof.lean) lets a worker load the next link after a successful borrow. Even if the search stops early, the load fits. Every continuing path observes the same value. Publication analysis cannot yet establish the complete mutation history, so the linked cell keeps its capacity and occupancy checks. |

These results concern addresses in the checked worker and its guarded copies. They do not establish equivalence of every preceding rewrite, branch simplification, reordered computation or dedicated kernel. C control flow, descriptor representation, linked object publication, the runtime and downstream compilation remain trusted.

A contiguous nest with a known outer trip and one latch can remain a C loop. The speed build lets Clang consider unrolling it with the checked exits in place. [Record exchanges](../Vive/Core/Optimize/RecordFields/Exchange.lean) retain both the new and displaced record. A field with the same SSA value at the same cell needs no transfer. A call, intervening write or control-flow join invalidates that snapshot.

[Square-root analysis](../Vive/Core/SSA/FloatFacts.lean) recognizes inputs with no negative ordered values, such as sums of squares. Clang can use a constrained IEEE square root there. Unknown inputs retain library domain-error handling. Neither analysis changes the order of floating-point operations.

## Proving word arithmetic safe

A checked sum compares the result with an operand. A checked product tests the high half for zero. [Word facts](../Vive/Core/SSA/WordFacts.lean) recover both questions from the SSA definitions. In a counted loop, a fitted address of the form `base + i` also proves the addition when `i` starts at zero and advances by one.

For a loop-carried word, the [arithmetic planner](../Vive/Core/Optimize/Loops/Arithmetic.lean) bounds each demanded expression by `a·x + b` over nonnegative mathematical integers. It takes the largest initial value and bounds every backedge, then computes how many visits can satisfy each overflow test. For example, folding an octet into `r*x + byte` needs a bound of `r*x + 255`, even if most input bytes are much smaller. If the proof needs no assumptions and covers every trip count, it applies to the original loop. Otherwise an ordered version can skip the proved tests if the trip fits. Longer inputs take the original checked loop, where leading zeros can keep the result small. The loop report shows the number of proved tests and any trip limit.

Some loops write narrow values into full-width record fields. The [field range planner](../Vive/Core/Optimize/Loops/FieldRanges.lean) uses those writes to propose a width. It solves the arithmetic again with that width, widening invariant inputs while enough checks can still be removed. The native loop tests those inputs once and tests the actual fields on each lap. If a field is wider, execution resumes at the original read, preserving earlier writes and the exact refusal behavior. Only straight successful paths qualify. Refusals that rejoin the loop could bypass a test.

## What a region can change

A descriptor holds the address and length of a view. A payload write can change the bytes at that address while preserving the length. To move a bounds check to the loop entry, the planner asks which edges can change the descriptor **and continue in the loop**. For example, a helper might shrink the buffer only on refusal. If refusal exits the loop, the original length still covers every store reached after a successful call. If refusal rejoins the loop, the next store needs its own proof. Scheduling also accounts for observations made before any exit, including a callback followed by a fault. One traversal of the loop forest computes both footprints. The native ABI determines whether a host field access reads storage directly or calls a provider. [Region effects](../Vive/Core/Optimize/Loops/Effects.lean) · [Call summaries](../Vive/Core/Optimize/EffectSummary.lean) · [Host projections](../Vive/HostView/ABI.lean)

In the direct RGB converter, each iteration passes a three- or four-byte pixel window to a helper that writes its channels separately. The planner projects the helper's stores back to the caller and records each field's offset, layout and value in source order. The first and last bytes define an envelope for alias checks. The stride proves that writes in adjacent iterations are independent. If a call requires a larger window than the fields it writes, its full window must fit. The scalar continuation handles a short window or a refused field, preserving the same visible prefix as the checked execution. For subsampled reads such as `u[x / 2]`, the compiler exposes a pair of pixels sharing one chroma sample. Clang picks the vector width.

[Lean checks](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean) that clipping the iteration count to the available input and output extents covers every read, store and helper window in the plan. This includes unsigned cursor arithmetic, groups of consecutive elements and ordered copies. It assumes the descriptors and cursor advances used by the generated code agree with those in the plan. [Record windows](../Vive/Core/Optimize/Loops/Lanes/Access.lean) · [Lane planner](../Vive/Core/Optimize/Loops/Lanes/Body.lean) · [RGB source](../../ports/ffmpeg/swscale/direct_rgb.vive)

An authored `region_expr` permits contraction within a floating-point expression. The arithmetic planner checks the caller's control flow, memory windows and conversion domains before selecting a native worker. An `ordered` expression identifies a recurrence whose evaluation order matters. The planner follows scalar and memory dependencies to the loop carrying that recurrence, leaving independent loops available for native optimization. The report identifies the expression policy and the first source operation that prevents admission. [Arithmetic planning](../Vive/Core/Optimize/ArithmeticRegion/Plan.lean) · [Ordered recurrences](../Vive/Core/Optimize/ArithmeticRegion/Ordered.lean) · [Inspection examples](../bench/optimizer/README.md)

## Which schedules share an implementation

The 21 names in loop reports identify choices the cost model can price independently. Several use the same analysis and lowering.

| Profile names | Shared work and reason for the alternatives |
|---|---|
| `structured`, `short`, `counted` | Discover the successful path from the header to its returning jump once. All three copy that path with the same C emitter and keep the original failure edges. A structured loop retests its counter after calls. Peeling and fitted accesses additionally prove a unit advance and a stable limit. Only fitted accesses may omit the checks covered by their entry guard. |
| `ordered`, `span` | Both use an ordered trip and its checked access spans. The shared-body variant tests the spans on entry and sets a flag used by the original accesses. The copied variant can also move invariant work or replace a whole transfer. |
| `predicate`, `byteRun`, `equalFields` | All skip a matching prefix. The first two share the bounded byte-load and comparison decoder. A predicate can have several rejection edges. A masked scan enters at the accepting latch and preserves whether the cursor advanced before a mismatch. Paired-field equality reads a second view and may dispatch directly on byte order. |
| `copy`, `move`, `repeatStore` | Bulk memory operations share candidate discovery. A bounded copy can commit a partial prefix and has two ordered exits. A same-view move needs direction and overlap proofs. A repeated store must prove the element fits its layout. Each retains its own completion code. |
| `lanes`, `channels`, `finiteFma` | Lanes and channels share the typed scalar expression body. Lane grouping needs dependence and replay checks. Channels prove independence across channels while carrying state between samples. Finite FMA relies on a guarded caller and a specialized worker. |
| `version`, `strip`, `affine` | Versioning clones a region with stronger bounds facts. A strip fits an inclusive strided read loop. An affine schedule can reorder a nest and must prove that the new order respects dependencies. |
| `counterCycle`, `countShifts`, `linearFold`, `record` | Each replaces repeated work with a summary. Their proofs cover a common counter exit, a closed-form shift count, a linear byte transition, and the words observable on record validation and refusal, respectively. |

[Checked laps](../Vive/Core/Optimize/Loops/Lap.lean) · [Ordered schedules](../Vive/Core/Optimize/Loops/Ordered.lean) · [Byte-scan recognition](../Vive/Core/Optimize/ByteScan.lean) · [Lowering recipes](../Vive/Core/Optimize/Loops/Implementation.lean)

## What additional loop structure buys

The planner uses checked trip counts, extents, effects and output demand to choose bulk transfers, grouped maps or affine schedules. A guarded transformation must preserve the original refusal and publication order; failed guards or speculative validation resume the checked scalar continuation. Floating-point groups additionally preserve admitted control state and status behavior.

For the detailed transfer, map, collection and affine cases, see the [dated implementation walkthrough](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/core/design/loop-optimizer.md#what-additional-loop-structure-buys). The current recipe table above and inspection output describe the selected implementation.

## Inspect, test and measure

Use the [optimizer workflow](../tools/optimizer.md) to select a worker, inspect chosen and rejected schedules, isolate a pass, and replay a snapshot. The [optimizer command reference](../bench/optimizer/README.md) covers report fields and focused test commands.

The range-planning study separates discovery, analysis, selection, rendering and complete Core export. The native suite measures execution of generated code. Downstream Clang or rustc compilation is a third clock. The report compares the original and current compilers on identical inputs and reports handwritten C++ and Rust controls separately. [Compiler timing harness](../../benchmarks/studies/core/range_planning/README.md) · [Native suite](../../benchmarks/README.md) · [Loop unification measurements](../../benchmarks/results/2026-11-03-unified-loops/README.md) · [Typed maps and bulk-transfer measurements](../../benchmarks/results/2026-11-03-typed-loop-bodies/README.md)

Lean proofs cover the modeled arithmetic, dependence certificates, storage invariant, continuations and prefix recovery. Differential tests exercise the integrated planner, native workers through C and Rust callers, including aliasing, refusal and caller-visible state. Recognizing an arbitrary source procedure as one of these modeled transformations is checked compiler code. The native emitter, runtime, external calls and downstream compilers also remain part of the trust boundary. [Core proof inventory](../Vive/Core/Proofs.lean) · [Checked optimizer integration](../tests/integration/checked_optimizer)
