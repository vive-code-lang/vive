# Checking explicit Core

The compiler records which slots are live at each instruction and which owners
it must release on a fault. The typing proof answers a specific question about
that record. Starting from the declared inputs, can an independent checker
derive slot states, loans, permissions and protocol grants that justify the
recorded decisions on every reachable edge?

From the repository root, with the [Core toolchain](../README.md#try-it), ask
about the [deque library](../std/owned_deque.vive).

```sh
./dev coverage core/std/owned_deque.vive deque_front
./dev coverage core/std/owned_deque.vive --typing
```

The first query follows `deque_front<T>` through the bodies it calls. Read
`exports[0].graph` to see whether the reader checked an open declaration
or selected concrete workers. `exports[0].proofs.typing` gives the verdict,
claims and assumptions for that graph. The second query checks all bodies
in the linked declaration graph together, including private and generic
procedures. Its verdict is at `typing.status`. On `unsupported`, start with
`typing.firstUnsupported` in the corresponding proof object. It identifies
the procedure and, for an instruction failure, its program counter (PC).

The [coverage guide](checked-declarations.md#check-proof-coverage) explains
which separate results concern execution, provider behavior and native lowering.

## What the checker decides

Consider the [loop regression](../tests/unit/CoreTyping.lean). The procedure
sets `scratch` to 7 before testing `n`. If `n` is zero it returns. Otherwise
it clears `scratch`, sets `n` to zero and repeats the test.

| Path to the return | State of `scratch` |
| --- | --- |
| The first test succeeds | Live, contains 7 |
| The test succeeds after the back edge | Vacant |
| Both paths considered | Possibly occupied, so a read requires more evidence |

A previous compiler queued the first success edge and later restored its stale
live bit. The regression checks the return's occupancy mask, inserts a read
there and expects rejection. Another case swaps two identically typed references
at a call. The exit bits still match, but the result would borrow from `b`
where the caller promised `a`. The checker tracks the origin as well as the type.

An explicit annotation (`notes`) supplies an incoming context at each
reachable PC. It describes the slot and loan states, known vacancies in sparse
storage, and the permissions and grants available to the instruction. There
are three ways to start a check.

| What you have | Lean entry point | What success establishes |
| --- | --- | --- |
| A resolved graph, its masks and proposed annotations | [`Typing.check`](../Vive/Core/Typing/Check.lean) | These exact annotations satisfy [`WellTyped`](../Vive/Core/Typing/Rules.lean). |
| A resolved graph with masks | [`Typing.certify`](../Vive/Core/Typing/Reader.lean) | The reader derived contexts from the entries, and the masks agree with them. This is the coverage path. |
| Allocated instructions, resolved declarations and a plan for preserving inputs | [`Typing.reconstruct`](../Vive/Core/Typing.lean) | There is a choice of masks for which the graph has a derived typing. The result includes the marked graph and its derivation. |

For explicit annotations, `check_iff` gives the exact decision.

```lean
Typing.check graph entry notes = .ok () ↔ Typing.WellTyped graph entry notes
```

The [signature rule](../Vive/Core/Typing/Signature.lean) checks slot types,
backing views and both declared exits. Each body needs an entry context.
The [typing environment](../Vive/Core/Typing/Environment.lean) resolves
slots, declarations and field paths for both the signature and the
[instruction rules](../Vive/Core/Typing/Operands.lean). Each instruction
needs valid operands and a compatible context on every outgoing edge.
A window check can refuse before a call starts,
preserving the original frame. Once the call starts, the caller must handle
both declared exits. Omitting a sparse refusal edge requires evidence of
a vacancy on every incoming path. Structural
permissions apply to each reachable component of a value, including recursive
storage. A fork splits the grants and must account for each possible join.

[`reachable_typed`](../Vive/Core/Typing/Rules.lean) lifts these local rules
to every path through the graph from the named entry. The [call, return and
fill theorems](../Vive/Core/Typing/Consequences.lean) identify unpassed caller
slots, required result origins and the vacancy left by a consumed ticket.

## Inferring the contexts

The [graph reader](../Vive/Core/Typing/Reader.lean) starts from the declarations and
allocated instructions. The plan specifies which inputs each callee preserves
on each exit. [`certifyWith_iff`](../Vive/Core/Typing.lean) decides whether a
derivation exists for a supplied plan.

```lean
(Typing.certifyWith graph entry plan).isOk ↔
  ∃ notes, Typing.Implicit graph entry plan notes
```

`Implicit` requires finite nominal specialization, the supplied preservation
plan, frames derived from each body's entry and a `WellTyped` result. The
decision ranges over finite assignments of structural permissions, shared
inputs, fault effects and grants. `certify_iff` specializes the theorem to
the plan the compiler infers and validates. Completeness is relative to that
plan. A client with explicit structural, alias and fault contracts can use
[`Typing.infer`](../Vive/Core/Typing/Inference.lean).

1. **Propagate the incoming frames.** Each [round](../Vive/Core/Typing/Propagation.lean)
   extends the table just enough to satisfy every outgoing `Next` edge.
   At a join, reads from different parents keep all possible parents in slot
   order. A forgettable value without parents can lose definite occupancy,
   as `scratch` does above. A vacancy survives only when the incoming paths
   agree. Losing that fact can make a refusal edge reachable. Incompatible
   states with no legal join cause rejection.
2. **Revisit changed sites.** Each change spends some of the table's finite
   precision. The [rank proof](../Vive/Core/Typing/Join.lean) lets the
   worklist run to stability without a loop or recursion depth limit.
   `certified_sites` identifies exactly the sites reachable through the
   typing rules once a body is entered. A disconnected cycle adds no duties.
3. **Check the inferred table.** The [principal solution](../Vive/Core/Typing/Principal.lean)
   is the most precise table satisfying the entry, slot bounds and successor
   constraints. `Flow.solution_iff` decides whether any such table exists,
   allowing different parent orders and incomplete tables at dead instructions.
   `Flow.explicit` embeds a checked annotation in those solutions and
   `certified_procedure` identifies the principal one in the certificate.
   The [transfer proof](../Vive/Core/Typing/Monotone.lean) covers intermediate
   windows in a retiring descriptor group and exact parents in partitioned
   records. Local operand and exit rules and the recorded masks must hold
   on the inferred table.
4. **Check protocol grants.** [Grant inference](../Vive/Core/Typing/Authority.lean)
   follows both call exits, window preflight, four worker outcomes and launch
   refusal. Grants must agree exactly at a join, so each reachable instruction
   needs at most one visit for this pass. `certified_grants` proves agreement
   with every valid explicit assignment at the inferred sites.
   `certified_minimal` shows that every such assignment with the same plan
   includes the inferred faults, permissions and shared inputs.

In the [shared call example](../spec/examples/shared-call-owner.vive),
`consume` drops `item` on success and returns it on refusal. At `joined`
the checker reports that `item` is live on one path and vacant on another.
The caller promises exactly the same exits as `consume`. Replace its body
with `call consume item gate ?` followed by `return ok`. Now refusal
returns `item` to the caller and success has nothing left to drop.

## Starting without admission masks

In the [`changedMask` regression](../tests/unit/CoreTyping.lean), a procedure
assigns 7 to an unused word. The test clears the recorded live bit at return.
A deliberately weakened explicit annotation says the word *may* be occupied
and passes `check` with the altered mask. `certify` infers definite occupancy
from the assignment and rejects the mask. `reconstruct` builds a new mask
with the bit set. These outcomes correspond to the three questions above.

Reconstruction infers contexts once and builds the live-slot and unwind masks
before checking the graph. `reconstruct_iff` has the following meaning.

```lean
(Typing.reconstruct graph entry plan).isOk ↔
  ∃ labels notes, Typing.Implicit (Typing.Masks.mark graph labels) entry plan notes
```

`resolved_erase` shows that replacing the old masks preserves the existence
of a reconstruction. [`Masks.infer_iff`](../Vive/Core/Typing/Masks.lean)
gives the corresponding result for a fixed explicit annotation. Once
reconstruction succeeds, `Reconstruction.agrees_iff` says the original
graph passes exactly when its live bits and duplicate-free unwind obligations
agree at every inferred site. `certified_masks` gives that agreement directly
for the ordinary reader. `Masks.admitted_order` also establishes equality
of the unwind list in the order emitted by `Check.flow`. Reconstruction
packs the inferred states with the [frame encoder](../Vive/Core/Check/Flow/Masks.lean)
used by admission. Its [bit law](../Vive/Core/Check/Flow/Presence.lean) covers
both live slots and partitioned owners due for cleanup. Frames wider than
64 slots use indexed words. Agreement also covers arbitrary-precision input masks.

[Frame admission](../Vive/Core/Check/Flow.lean) processes a transient
frame while its predecessor is still current. If a refusal loops back, it
can queue a newer success before the older one arrives. To keep both inputs
at that join, the [predecessor pass](../Vive/Core/Check/Flow/Targets.lean)
counts the success target twice whenever the refusal can continue.

The [priority pass](../Vive/ControlFlow/Priority.lean) visits instructions
in reverse postorder. At position `i` it writes priority `i` for the
instruction and `i + 1` for each successor. The writes never decrease
a priority. A loop header therefore ranks just after its last backedge,
letting pending arrivals at a join inside the loop merge before the next
iteration. If two paths are invalid, the first diagnostic follows this order.

The checker and optimizer share a [depth-first walk](../Vive/ControlFlow/Forest.lean).
[`Forest.order_spec`](../Vive/ControlFlow/Forest/Traversal.lean) proves that
the entry comes first, vertices occur once and every successor is present.
Only clients that need to translate between instruction numbers and positions
build the [inverse index](../Vive/ControlFlow/Layout.lean).

[The merge](../Vive/Core/Check/Join.lean) stops immediately when both
paths share one immutable frame. For distinct frames it starts merging
at the first slot whose incoming state the earlier visit cannot absorb.
[The proof](../Vive/Core/Check/JoinProof.lean) shows that skipping this
prefix preserves the result and the first error of a full scan.

The [priority queue](../Vive/Analysis/OrderedQueue.lean) merges sorted runs.
The [worklist proof](../Vive/Analysis/OrderedWorklist.lean) relates frame
admission to a single list in priority order, including duplicate edges
and the first error. The [gap solver](../Vive/Core/Difference/Plan.lean)
uses this queue to [widen in source order](../Vive/Analysis/Flow/Solver.lean),
with at most one pending entry per instruction. The
[checker benchmark](../../benchmarks/studies/core/surface_lift/README.md#measure-joins-in-the-checker)
varies the frame width and the number of pending branches separately.

## Termination and the compiler boundary

The reader checks for [growing nominal cycles](../Vive/Core/Typing/Nominals/Edges.lean)
before inferring permissions. A field `slots<Tree<T>>` inside `Tree<T>`
reuses the same type argument on each traversal. A field
`slots<Tree<cell<T>>>` adds a `cell` on every traversal.
[`Nominals.dependencies_eq`](../Vive/Core/Typing/Nominals.lean) identifies
the reader’s parameter edges with the declaration checker’s edges in reverse
order. [`Nominals.admits_iff`](../Vive/Core/Typing/Growth.lean) rules out
a return path for any edge that adds a type constructor.

Declaration order suffices when rank never falls along an edge and rises
strictly along every growing edge. For other layouts the reader uses the
same indexed component check as declaration admission.
[`TypeGrowth.bad_iff`](../Vive/Core/TypeGrowth/Completeness.lean) and
[`first?_eq`](../Vive/Core/TypeGrowth/Indexed.lean) identify the first
growing edge on a cycle in the supplied order.

[`CheckedRecords.admitted`](../Vive/Core/Check/NominalGrowth.lean)
establishes this property for the ordered catalogue. Each
[structural property](../Vive/Core/Requirements/Components.lean) specifies
the component types that need the same permission. [Generic inference](../Vive/Core/Requirements/Predicate.lean)
follows these components to identify required parameters. [Typing](../Vive/Core/Typing/Duties.lean)
checks that the supplied permissions cover the components. The compiler also
constructs a finite layout for a C object. A [standalone permission check](../Vive/Core/Typing/Contracts.lean)
visits each distinct demand once and rejects a missing rule on that visit.
The [finiteness proof](../Vive/Core/Typing/Nominals.lean)
bounds substitutions by ranking parameters and using the original field and
operand types. The executable visits the actual [structural and alias
obligations](../Vive/Core/Typing/Contracts.lean) and [fault dependencies](../Vive/Core/Typing/Faults.lean).
`contracts_terminate` covers rejection as well as success.

The [plan solver](../Vive/Core/Preservation.lean) follows demanded inputs
through calls and solves both exits together. As it discovers a formal, it
records which callees receive it and which callers to revisit if a claim
fails. Each dependency comes from a finite argument list. Requeuing removes
a claim, and the worklist shrinks between removals. `CallFrame.infer_iff`
says an input is preserved on an exit exactly when some closed plan
justifies it. For each claim, the
[control-flow traversal](../Vive/ControlFlow/Reachable.lean) can visit an
instruction twice, once with the input held and once after a possible change.
[`CallFrame.checks_iff`](../Vive/Core/CallFrame/Checks.lean) relates this
check to all syntactic paths to the exit. A property that depends on a
particular runtime value or an opaque implementation may therefore be
unavailable.

The compiler [checks declarations](../Vive/Core/Check/Declarations.lean)
before resolving procedure bodies. Procedure arguments and record declarations
use the same [name index](../Vive/Analysis/NameIndex.lean). Building it
reports a repeated name. `NameIndex.checked_iff` proves that it accepts
exactly the lists with distinct names and finds the same declaration as a
search in source order. The [record checker](../Vive/Core/Check/Records.lean)
takes just the record list and uses the index for anchored fields, paired
positions and projections.
For a refused `paired` declaration, the diagnostic identifies repeated,
missing or ineligible fields. A `via` mismatch reports the anchor type
expected for the nested position. The same index serves derived permissions,
C object layouts and procedure slots.
`Check.records_checked` proves that every input record passed its field
and attribute checks and that ordering returned the checked record list.
`CheckedRecords.perm` shows that ordering preserved every declaration.
[`CheckedRecords.lookup` and `CheckedRecords.nominal`](../Vive/Core/Check/Nominals.lean)
establish that lookup is unchanged and each ordered record satisfies
[`Typing.Nominal`](../Vive/Core/Typing/Records.lean), including distinct case tags and their field counts.
When inline layouts form a cycle, the [layout checker](../Vive/Core/Check/Inline.lean)
traces the fields in one cycle, such as `Right.payload -> Left.next -> Right`.
Other records that depend on that cycle are omitted. Storing recursive
children in `slots<T>` breaks the inline dependency on `T`.

A declared slot, a
[temporary slot introduced by a call](../Vive/Core/Check/WorkingSlots.lean)
and a type used in a layout query pass the same
[slot type check](../Vive/Core/Check/SlotType.lean). A typed view requires
a storable element type and a C object layout for that element.
Views of the same product and type arguments reuse its declaration check.
[`Admissions.require_eq`](../Vive/Core/IR/ObjectQueries.lean) proves that
this gives the same answer as validating the layout from scratch.
`SlotChecks.eq_direct` proves that the shared name and layout lookups
return the same values and errors as the direct slot check.
The [recursive type check](../Vive/Core/Check/Type.lean) takes a lookup
from a name to an optional record. [`validType_iff`](../Vive/Core/Typing/Type.lean)
proves that it decides `Typing.Formed` for any such lookup. Both readers
work without a procedure or C layout catalogue.
The [open interface checker](../Vive/Core/Check/Interfaces.lean) names the
interface, method and type when a slot fails. `RecordScope.methodChecks`
preserves the record index and checked field layouts across declaration
ordering. Method tables and [foreign procedures](../Vive/Core/Foreign/Profile.lean)
share those checks. `Check.method_checked`
proves that each slot passed the rules for its transfer, edit or loan.
During [package admission](../Vive/Compiler/Package/Load.lean), the same
error identifies the declaring package and module. For example,
`contract@1/decoder.Decoder.accumulate` names a method of `Decoder` in
module `decoder` of package `contract@1`.

Each [slot state](../Vive/Core/Loans/State.lean) records its immediate
lenders. The [loan search](../Vive/Core/Loans/Search.lean) follows exact
projections toward the declared lenders. At a join, every possible
parent must be covered. The search builds a graph of borrowers only
when direct traversal cannot settle the query.
[`CoveredBy.check_iff`](../Vive/Core/Loans.lean) equates this decision
with the inductive rule, including for cycles.

When merging read loans or opening a record in place, the checker keeps
each immediate parent once in slot order. [`orderedParents_eq`](../Vive/Core/Check/ParentOrder.lean)
proves that ordering just those parents agrees with scanning the whole frame.

The slot checker uses the record index to resolve a position's
[view roots](../Vive/Core/ScopedRecords.lean) and check whether an
edited record can lend a window. [`Check.declared_checks`](../Vive/Core/Check/SlotDeclarations.lean)
recovers the position, loan and initial local checks in source order.
For positions, [`PositionViews`](../Vive/Core/IR/PositionViews.lean)
resolves each backing view to the first slot of that name in the frame.
For a position argument, the view must be a live argument on both exits.
Two positions can hand off a mutable descriptor if their lifetimes do
not overlap. The [position checker](../Vive/Core/Check/PositionDeclarations.lean)
reports both names, the descriptor and the boundary if they overlap.
[`Check.mutable_positions_exclusive`](../Vive/Core/Check/Anchors.lean)
proves that declaration admission excludes such an overlap at entry,
on success and on refusal.
The [lender lookup](../Vive/Core/Check/LenderNames.lean)
selects the first matching argument in declaration order. Loan checks
read that argument's type and lifetime. Method comparisons use its
position so the two procedures can name their arguments differently.
[Linked frame comparisons](../Vive/Compiler/Correspondence/Link/Frame.lean)
use the same lookup over the arguments followed by the locals, preserving
the declared order of each loan’s roots.
For `val` inputs and staged results,
[`Check.scopeNames`](../Vive/Core/Check/Declared/BindingNames.lean)
establishes that every loan still names its original slot. With many
loans, only names involved in a private rename need a position search.

When a record derives `copy`, `forget` or `share`, [declaration admission](../Vive/Core/Check/Derivations.lean)
remembers the field types it has already checked for each permission.
`Box<word>` and `Box<owner>` are distinct specializations.
[`Derivations.add_correct`](../Vive/Core/Check/DerivationsProof.lean)
equates each decision with a fresh structural check and shows why the
updated set is safe to reuse in the same record scope. On refusal, the
diagnostic names the first type that lacks the permission. For example,
if `Box<T>` stores a `T` and derives `copy`, a record containing a
`Box<owner>` cannot derive `copy`. The diagnostic identifies `owner`.
Remove `copy` from the outer record and move or borrow that record.

The typing reader starts at the resolved graph, assuming its layouts, primitive semantics,
host and imported contracts, and concrete body selection. Open type
parameters retain their structural requirements. An overridable method's
default body cannot justify omitting a refusal edge for every implementation.
[`selected_exit`](../Vive/Core/Typing/Consequences.lean) ties the exit
guarantee to the body selected at a concrete call. The result checks the
mask producer's output on this graph. Resolver completeness, execution
behavior and machine code require their own evidence.

To trace an operation before graph typing, start with the
[operand catalog](../Vive/Source/StorageOps.lean). The framed frontend
and [Core instruction dispatch](../Vive/Core/Check/Resolve/Opcode.lean)
share its name index. For example, `slice.read` selects the
[byte reader](../Vive/Core/Check/Resolve/Bytes.lean), which binds the
destination, slice and index and decodes the byte layout.
[`resolve_iff`](../../proofs/lean/ViveProofs/CoreSyntax/StorageOp/Resolver/Complete.lean)
relates successful resolution to the specified operation on those slots.

When the lexical scope matches the graph environment,
[`Matched.bytes`](../Vive/Core/Check/OperandTypes/Bytes.lean) proves the
slot bounds and operand types of that result. For other ordinary
instructions, [`Matched.ordinary`](../Vive/Core/Check/OperandTypes/Ordinary.lean)
selects the proof for the corresponding reader. Elaboration can also
introduce [loan and synchronization commands](../Vive/Core/Check/Resolve/Generated.lean)
whose opcodes contain spaces. Loan endings, bank commands and library
protocols need a successful flow step.
[`Resolved.check`](../Vive/Core/Check/OperandTypes/Reached.lean) combines
that step with the bounds established during resolution.
