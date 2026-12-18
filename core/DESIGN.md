# How Core checks and executes a procedure

Core turns each procedure into a graph of instructions with an explicit destination for each outcome. The checker establishes which values, loans and obligations reach each instruction. The reference interpreter executes the graph. The native backend uses those same facts to choose what C to emit. Follow the [two-child buffer example](README.md#try-it) through these stages, or look up a language rule in the [Core specification](spec/SPEC.md).

## The language that is checked

```text
Core procedure ──────────────────┐
                                ├── resolved declarations and calls
Surface definition ── lowering ─┘               │
                                                ▼
                                 checked procedure graph
                                 ├─ instructions and value names
                                 ├─ occupied slots and cleanup
                                 └─ success and refusal edges
                                     │                   │
                                     ▼                   ▼
                              reference execution   optimizer plan
                                     │                   │
                                     ▼                   ▼
                              values and receipts     C workers
```

The [file loader](Vive/Compiler/Load.lean) resolves imports and declarations in their defining modules. At a call, the [binder](Vive/Source/Call.lean) maps each formal parameter to a caller slot or a value. The [checker](Vive/Core/Check.lean) establishes what the callee may access and what comes back on each exit. A procedure that refuses after consuming a resource can leave a different set of live slots from one that refuses before the handoff. The caller must satisfy the contract of the edge it actually takes.

A [checked procedure](Vive/Core/IR/Program.lean) stores its declaration, its graph in static single assignment form (SSA), and the occupancy and cleanup information at each instruction. The [typing guide](design/explicit-typing.md) walks through a loop in which a slot is occupied on the first visit and empty after a backedge. For the state at a specific source line, [inspect the call](design/checked-declarations.md#inspect-a-call).

## Values and permissions

A *place* is a storage location. An SSA name identifies the value at a particular point in the program. Writing to a place changes the value there. Copying a word can give two places the same value. A borrow continues to designate the original place, including the path to a field inside a record. Substituting an equal value in another record would change which object the caller can access. See [places and SSA operands](Vive/Core/SSA/IR.lean), [borrow lowering](Vive/Core/Optimize/Borrows.lean) and [the loan rules](spec/SPEC.md#vc-005).

## Responsibility and control flow

In [`split-view.vive`](examples/split-view.vive), `proc main in buffer value ok value:word err -` reserves two slots. Both start vacant. The success exit promises a word in `value`. The refusal exit promises an empty frame. Neither exit transfers ownership of the buffer to the caller.

| Point in the procedure | Owner and next action |
| --- | --- |
| `alloc buffer 2` refuses | No owner was created. Jump directly to `failed` and return `err`. |
| Allocation succeeds | The parent owns one allocation. The two children receive write access to the disjoint ranges `[0,1)` and `[1,2)`. |
| The views finish | The parent can read both cells again. It loads the second word, releases the buffer and returns `11`. |
| The views or load take a refusal edge | The parent still owns the allocation. The shared `drop` block releases it before `failed`. |

From `core/`, inspect how the shared cleanup block receives its argument.

```sh
lake exe vive ssa examples/split-view.vive main
```

At block `^5`, the line `%buffer.5 = phi(^1.err %buffer.0.ok, ^2.err %buffer.1.ok)` selects the buffer state from the incoming edge. A refused view uses the state after allocation. A refused load uses the state after the writes. The block releases whichever state arrived, exactly once. The allocation refusal goes straight to `^6` because there is nothing to release. The [SSA builder](Vive/Core/SSA/Build.lean) distinguishes these outcomes even when they share a destination. The [allocation proof](Vive/Core/SSA/Allocation.lean) shows that a redirected read keeps its declared type. [Address operands](Vive/Core/SSA/Correctness.lean) keep their original place.

A [physical frame](Vive/Core/SSA/Physical.lean) has no SSA block map. In a full listing the [printer](Vive/Core/SSA/Print.lean) labels each instruction with its PC and shows every branch target. On return, `@value` names the allocated slot.

[Instruction analysis](Vive/Core/SSA/Builder.lean) produces an [index](Vive/Core/SSA/Index.lean) of reads, writes on each exit and incoming edges. [Renaming](Vive/Core/SSA/Renaming.lean) tracks the last known value of each slot along consecutive instructions when each has just one incoming edge from the previous instruction. An unwritten input keeps one name across the graph.

For earlier definitions, the builder computes a [history of predecessor paths](Vive/Core/SSA/History.lean) on demand. Each path records the [slots written](Vive/Core/SSA/SlotSet.lean) on the way. When two paths share an earlier site and neither writes a given slot, its name there reaches the join. The history can skip a long span at once, with a [derivation](Vive/Core/SSA/Derivation.lean) through the individual edges. Reads inside a loop retain the path from its header, so loop analysis can find inherited names in the header's [sparse row](Vive/Core/SSA/Values.lean).

When a join still needs a name, the builder installs a provisional parameter before following backedges. It ignores that parameter when comparing the inputs. If the remaining definitions agree and no recursive lookup used a parameter of this block, the builder returns the common name directly. Otherwise it records the inputs as a [block parameter](Vive/Core/SSA/Names.lean). A two-way join stores its two inputs directly. At a larger join, all parameters share the edge order. The builder uses complete rows saved at block exits when available. Otherwise it groups incoming edges in a balanced tree and reads their shared sources together. [Substitution](Vive/Core/SSA/Substitution.lean) resolves equivalent names, including earlier uses of a provisional parameter. On entry to the block, [all parameter assignments](Vive/Core/SSA/Arguments.lean) read from the same predecessor state.

For the `cleanup` instruction, SSA and the Reference provider share a [list of word and owner slots](Vive/Core/ValueInputs.lean). It excludes retained inputs. [`cleanup_iff`](../proofs/lean/ViveProofs/Optimization/Naming/Action.lean) proves that the list contains exactly the in-range slots marked for cleanup by the typing transition.

## Concurrency and resource identity

The view example partitions *access* to one allocation. [`relay.vive`](examples/relay.vive) partitions *ownership* between workers. The sender gets the transmit grant and a word. The receiver gets the receive grant and a buffer. After both workers return, the parent loads the word from the returned buffer and releases it. In [`double-release.vive`](examples/double-release.vive), the child releases the allocation itself. The parent’s attempted release is rejected because its slot is vacant on the return edge.

At the root, argument slot `i` starts in bank `i`. Local bank numbers start at the scheduler’s counter, which advances by the number of locals on each entry. The [initial frame proof](Vive/Core/Reference/BankLifetime/Initial.lean) establishes when those numbers are distinct.

When a worker receives a slot, its bank history follows the value. The [reference scheduler](Vive/Core/Reference/Scheduler/Execution.lean) uses the same [argument list and transfer functions](Vive/Core/Reference/CallFrame.lean) for both. A worker frame starts with its arguments. Its locals follow in declaration order and start vacant unless they name a byte literal or capture an input view. The [frame proofs](Vive/Core/Reference/SlotRelation.lean) show how a row of facts stays aligned with the values as they move. For an ordinary call that passes a whole resource once, the [custody proof](Vive/Core/Reference/CallCustody.lean) shows that the callee receives it and the suspended caller’s slot is vacant.

The [call execution proof](Vive/Core/Reference/CallExecution.lean) relates a callee’s separate run to the instructions it executes with its caller on the stack. On return, the caller can use the remaining instruction budget. [Checked forks](Vive/Core/Reference/WorkerExecution.lean) apply the same proof at each worker’s call site.

The [machine continuation](Vive/Core/Reference/Machine/Execution.lean) records the suspended frame and both return edges. A worker can receive a slice of a byte view. On either ordinary return, the [saved parent view](Vive/Core/Reference/Preparation.lean) replaces the worker’s descriptor at that position. Writes to the underlying bytes remain visible. The caller then receives the returned slots [in argument order](Vive/Core/Range/Restoration.lean). If several positions share a caller slot, the last one determines its value.

On a fault the machine releases the active frame, then each suspended caller from nearest to oldest. It visits live slots in reverse order within each frame. The [destruction proof](Vive/Core/Reference/Destruction/Unwind.lean) equates this traversal with the ordered inventory of released values. The [stack proof](Vive/Core/Reference/InstructionStep.lean) shows how an enclosing caller affects each machine step.

Given the original caller slots, the argument indices, and the callee’s reply with any window parents restored, [`SlotTransfer.restored`](Vive/Core/Reference/SlotTransfer.lean) describes the resumed caller slots. The [return proofs](Vive/Core/Range/Restoration.lean) show that unpassed slots keep their values. If a caller passes the same slot more than once, the [last matching argument](Vive/Analysis/ListCounts.lean) supplies its value on return.

A library can also give a resource a protocol state. In [`service.vive`](examples/service.vive) the receiver must settle its transaction on both exits. A lost acknowledgement leaves the outcome uncertain. The receiver reconciles it before issuing a receipt. The guarantee depends on an authoritative reconciliation operation. See the [resource rules](std/resource.md), [synchronization guide](std/sync.md) and [settlement model](Vive/Protocol/Transaction.lean). The [task protocol proof](Vive/ProtocolLibrary.lean) accounts for the owner while its call is pending and reattaches the receipt on return.

## Implementation boundary

Ask about a particular entry before relying on a proof. From `core/`, run the query below and read `exports[0].proofs` and `exports[0].nativeTrust`.

```sh
lake exe vive coverage examples/split-view.vive main
```

| Field | What it says for this example |
| --- | --- |
| `typing` | `proved`. An independent reader reconstructs a valid typing for the resolved graph and checks its recorded occupancy and cleanup. |
| `scheduler` | `proved`. The projected scheduler preserves typing on every finite schedule under the stated primitive laws and initial conditions. |
| `sourceEvaluation` | `unsupported`. This query concerns a retained Surface definition. The example is authored directly in Core. `firstUnsupported` explains the boundary. |
| `nativeBounds` | `proved`. Read `counts` to see which access decisions the proof covers. Here the report records one access retaining its check. |
| `nativeTrust` | `proved` is false. The report lists the trusted components, including C rendering, the downstream compiler and host adapters. |

The query’s exit code tells you whether it ran. Each proof has its own verdict, claims and assumptions. For mixed programs, the [source correspondence proof](Vive/Compiler/Correspondence/Whole.lean) relates selected definitions after lexical expansion and resolution to their linked reference execution with the same provider replies. The [coverage guide](design/checked-declarations.md#check-proof-coverage) explains the fields and how to query a whole package. For actual machine code, [differential tests](tests/integration/differential/README.md) compare reference and native observations on concrete inputs.

### What the whole-program theorem says

Given an accepted program, a represented entry, a valid initial world and primitives satisfying their library laws, every finite prefix of the [modeled scheduler](Vive/Model/Scheduler.lean) retains a typing for running tasks, suspended callers and returned children. A completed return satisfies its declared exit. A blocked peer can keep an obligation live indefinitely. [Progress checks](std/sync.md#check-for-deadlock) address the separate question of whether work can advance.

The [grant checker](Vive/Core/Check/Capabilities.lean) maps each protocol instruction to an operation on the [standard context](Vive/Std/Rules.lean). Its [protocol rules](Vive/Protocol/Rules.lean) say which permissions each reachable exit retains. The [standard model](Vive/Std/Model.lean) proves that the [linked runtime](Vive/Std/Runtime.lean) obeys these same rules. Import `Vive.Model.Encoding` to check permissions, `Vive.Std.Runtime` to execute a step and `Vive.Std.Model` to use the library laws. The [entry and return proofs](Vive/Model/Scheduler/Grants.lean) describe the initial store and the observations promised on return for the grants a service received.

The [scheduler graph](Vive/Language/Program.lean) pairs each instruction with its input type. [Inference](Vive/Elaborate.lean) computes these types from the procedure boundaries. The [checker](Vive/Language/Check.lean) validates each possible transfer before the [machine](Vive/Language/Runtime.lean) runs the erased instructions. Import [`Vive.Model.Scheduler.Check`](Vive/Model/Scheduler/Check.lean) to certify a resolved table. [`Vive.Compiler.Scheduler`](Vive/Compiler/Scheduler.lean) projects a checked Core graph into this model. Add [`Vive.Compiler.Load`](Vive/Compiler/Load.lean) if the input is source text or files.

To prove an invariant of the shared store, show that the actions permitted to the running tasks preserve it. `Language.run_preserves` carries that invariant through the schedule. For example, [`Frame.linked_absence`](Vive/Frame.lean) uses it to show that a helper leaves a parked capability’s store unchanged.

The [common theorem](Vive/Language.lean) composes with [library laws](Vive/Link.lean). For instance, [allocation history](Vive/StandardHistory.lean) accounts for each issued buffer by its live holder or release receipt. The [view checker](Vive/Memory/Check.lean) admits compatible loans. The [view model](Vive/ViewOrder.lean) and [native lowering proof](Vive/NativeViews/Proof.lean) relate the emitted access sequence to the final store of each legal interleaving. The [publication model](Vive/AtomicLibrary.lean) ties a read to an acquire that observes the matching release. The [host resource theorem](Vive/HostCompilerProof.lean) concerns the acquisitions, transfers and releases in its checked host plan. Each theorem has its own representation and premises.

## Source algorithms and native support

Start an algorithm in the [checked library](std/README.md). For example, [compaction](std/compaction.vive) moves unread elements into holes and returns the contiguous buffer through `compact.close`. Allocation and structural disposal cross the [runtime boundary](runtime/README.md). If a caller needs a fact about ownership across a call, express it in the signature. If the fact follows from the existing graph, the optimizer can derive it at the use. A primitive needs a contract for its effects and each possible outcome.

## Implications for generated code

The reference interpreter and native backend share the [entry checks](Vive/Compiler/Entry.lean) for a standalone word result or a service with [host grants](Vive/Runtime/Grants.lean). The [native module](Vive/Core/Native/Module.lean) selects procedures reachable from the export root. The [worker planner](Vive/Core/Native/WorkerSelection.lean) selects the bodies for each concrete instance. At a [callable host boundary](Vive/Core/Native/CallBoundary.lean), both engines can [rule out the failure edge of a word load or store](bench/optimizer/cursor-bounds/README.md) before checking for service grants. A callable wrapper validates host arguments and publishes the declared outputs. A [borrowed binding](Vive/Core/Native/BorrowedABI.lean) must preserve the caller’s original backing storage. For executable builds, host exports and target-specific instructions, see the [native manual](tools/native.md).

The [worker renderer](Vive/Core/Native/WorkerBody.lean) assembles declarations, bodies and cleanup labels. A [leaf adapter](Vive/Core/Native/WorkerLeaf.lean) handles a linked worker, assembly implementation, ambient floating-point operation, region or foreign provider.

For checked instructions, the [block renderer](Vive/Core/Native/WorkerBlocks.lean) routes loop entry through the selected guard and sends internal jumps to the matching loop body. Ordinary and specialized blocks use the same [instruction renderer](Vive/Core/Native/Instructions.lean). A checked step names [success and refusal edges](Vive/Core/Native/Edges.lean). [Word operations](Vive/Core/Native/Instructions/Words.lean) can fold a comparison or combine adjacent instructions. [Indexed storage](Vive/Core/Native/Instructions/Storage.lean) resolves the element type and backing place used by reads, transfers and occupancy updates. [Calls](Vive/Core/Native/Instructions/Calls.lean) also handle fault cleanup and parallel joins. The [C statement renderer](Vive/C/Statement/Render.lean) resolves jump targets after the worker has all its blocks.

An expression such as `Envelope(7, Loaded(move data))` can construct
the payload directly in the returned envelope. The [emitter](Vive/Core/Native/Emitter.lean)
works back from each pack or move, assigning a temporary the address of
its next consumer when the storage is vacant and the temporary has no
other use. The checked slots keep their separate ownership histories.

### Optimizer facts and compile cost

A successful four-byte read establishes that a two-byte read at the same offset fits the same descriptor. A subsequent call may write the index or replace that descriptor. The [address analysis](Vive/Core/Optimize/Elision/Flow.lean) tracks whether that fact survives each call exit. [Load forwarding](Vive/Core/Optimize/Access.lean) also tracks writes to the payload and the slot holding the saved value. The [difference planner](Vive/Core/Difference/Plan.lean) projects the relevant SSA values and solves for gaps such as `offset + width ≤ length`. A [certificate](Vive/Core/Difference/Certificate.lean) checks the facts on each projected edge. Across overlapping slices the planner remembers the largest proven width at each requested site. A gap it cannot prove leaves the access checked. The [optimizer guide](tools/optimizer.md) shows how to inspect decisions. The [compiler-scaling study](../benchmarks/results/2026-11-14-linear-compiler/README.md) measures the cost of producing plans separately from native execution.

In the [histogram example](bench/optimizer/call-effects/histogram.vive),
`walk` saves `links[cursor]` before `bump` updates `bins`. The helper
receives only scalars and exclusive owners, so the optimizer discards
saved cells that depend on any of those arguments. The link table, cursor
and saved word stay with the caller, so `walk` reuses the word. A possible
write through an alias or an external effect discards all saved cells.

### Loop planning and lowering

The [loop planner](Vive/Core/Optimize/Loops/Plan.lean) identifies a header and its backedges, derives bounds from the loop parameters, and checks which effects can be reordered. Reordering stores can change the bytes a caller sees if a later iteration refuses. A plan must preserve that visible prefix. If an entry guard fails, execution starts with the scalar body. If a speculative group fails validation, execution resumes at its first uncommitted iteration. The [loop guide](design/loop-optimizer.md) explains how to inspect the selected plan for an export and the alternatives it rejected.

## What general expressiveness means here

Core supports recursive procedures and stateful indirect calls. The [counter-machine translation](Vive/SystemCounters.lean) establishes computational universality under unbounded abstract storage. The [expressiveness guide](design/expressiveness.md) separates that result from the finite storage and failure behavior of executable programs.

## What the experiments decide

| Design question | Worked example |
| --- | --- |
| Which element can a caller remove from sparse storage? | [Track the occupied slots](design/slot-ranges/README.md) |
| Who must finish an operation after a worker starts? | [Give each resource phase its own contract](design/protocol-obligations/README.md) |
| Does a word represent a float’s bits or its numeric value? | [Choose a floating-point conversion](design/ieee/README.md) |
| When can a generated C entry assume exclusive access to its receiver? | [Trace a mutable receiver through a Rust call](design/typed-receivers/README.md) |

Use the [Core fixture guide](bench/README.md) to choose an independent observer for a change to a contract, optimization or host adapter. Use the [Core plan](PLAN.md) for open engineering decisions. The [earlier design discussion](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/DESIGN.md) preserves the full model inventory, compiler experiments and measurements at their original scope.

## Research precedents

The [value-use and call-transport review](../docs/research/value-use-and-call-transport.md) compares design choices against observable caller behavior. The [Core qualification plan](design/value-transport-plan.md) identifies the experiments needed to choose between them. The [research index](../docs/research/README.md) collects the underlying studies.
