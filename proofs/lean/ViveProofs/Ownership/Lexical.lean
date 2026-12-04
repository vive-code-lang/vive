-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Link
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Inert
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
import ViveProofs.Ownership.Divergence

/-!
# Lexical derivations for owners, host views and framed calls

`Lexical.Owned.program` reads the retained value definitions under
their selected names. `program_authored` identifies each original
definition. `ResultOf` interprets its expressions, statements and
cleanup over the supplied inputs, vacant extra cells and ordered
replies. `Effects` interprets every authored helper recursively and
applies each release to the current memory. Calls across the source
boundary use the actual selected worker or native provider. This
includes an explicit Core provider and any generated adapter. In
`typed_modules/places.vive`, the lexical body of `run` invokes the
framed `project` worker. In `typed_modules/reader.vive`, `read`
evaluates the imported `round_trip` call through its selected
adapter before the subtraction and the `Digit` check. In both cases
the supplied transition includes the physical helper’s memory effects.

The `sourceLexical` report gives the direction `referenceToSource`
when a completed serial Reference invocation has this derivation.
Its outcome, values at the prescribed result positions, final memory
and provider state agree. The caller supplies the declared shapes and
entry occupancy. A native leaf meets `Typed.Reply`, its declared
completion and resulting role shapes. For the closed oracle this
premise follows from `Provider.closed_supplies`. The reader checks
the selected graph's typing and all implementation conditions of
`Typed.prefix_typed`. In particular a discarded word or borrowed
byte-window descriptor has its declared physical representation.
Its disposal leaves the memory intact. `Available.inert` gives this
property at every reached caller frame. Opening a stored variant
inside a loop uses the vacant field slots certified on every backedge.

A captured host record supplies its fields by declared position.
A checked index into a captured host slice uses its original bounds.
The lexical protocol evaluates the subscript before inspecting the
field, including a helper call used to calculate the position.
`Effects.textDecision` identifies the text views at a comparison and
its response in the current memory. `Marked.equalText_iff` gives
equality of their byte ranges, including views in different regions.
`Marked.compareTextRun` reconstructs the physical comparison from
those ranges and preserves the entire memory and slot vector.
Unsigned division checks the divisor. A shift checks the count,
and a left shift checks whether the result fits the word.

The `equivalence` direction also constructs a physical invocation from
a finite lexical derivation. `Lexical.Owned.Exact.Runs` computes each
request from the source protocol, the declared parameter roles and the
public part of each earlier reply. A source helper runs recursively.
External calls use their supplied response. The visible result lanes
of a value definition start after its parameter lanes. Their full
width comes from the source result type, as stated by
`Exact.Certificate.projection`. The same public reply includes each
nominal view or edit grant in its original position. The lexical
state retains the current grant at the binding site through an
ordinary return or cleanup, as checked by `Exact.granted_value`.

A loop captures its lexical bindings in order. `Exact.Seeks` carries
them across any finite sequence of backedges and consumes earlier
replies in order. `Exact.canonical_handoff` identifies the current
operand of every binding in the next visit. `Exact.captured` and
`Exact.visits` justify the physical placements the checker proposes
for those values. Each round includes the current grants at its exits.
`Marked.WordReturn.CheckedAt.bounded` proves a result ceiling from
literal assignments on every edge into a successful return. A nested
count can use that ceiling when an acquiring helper supplies its
endpoint after settling its own resources.

For successive matches `Marked.Series.pieces_exact` identifies the
sequence of authored statements. `Exact.Joins.sequence` introduces a
fresh lexical phase for each piece. Its input vector has the current
values of the named formals in declaration order. `Exact.Joins.join`
composes the path to that boundary with the proof of its tail. All
earlier branches reaching the same join share the tail proof.

`Certificate.equivalence` checks the stronger protocol for the whole
family. `Exact.progress` checks accessibility of the intervening
silent transitions. At a loop head, `Exact.Progress.Counter.decreases`
uses the strict upper-bound test and an exact increment at the
backedge. The increment advances the index in natural numbers. A
static rank decreases on every remaining silent edge. Settling an
outer loop may discharge a continuation of its inner loop.
`Exact.exhaustive_passes` discharges the self-edge at a final variant
test when every other tag was excluded along the chain of failed
tests leading to this location. The active tag
belongs to the declared alternatives by physical slot typing.
`Exact.Member.locate` finds the physical request or return matching
the next source action. `Exact.Certificate.emits_iff` equates
`Exact.Produces` with the existence of a serial Reference return with
that outcome, exact public result, memory and provider state. Both
directions use the typed input and native response conditions above.

`Exact.Certificate.tree_iff` gives the equivalence for each entire
ordered public invocation tree. A response node contains the
request, public reply, nested retained invocation, memory and
provider state at resumption. An opaque worker supplies its public
reply and resulting state. `Exact.Records` and `Exact.Details`
associate trees with lexical derivations and physical histories,
respectively. The tree theorem permits nondeterministic suppliers.
`Exact.Certificate.history_iff` projects the direct replies of the
root in order. `Exact.produces_recorded` and `Exact.emits_recorded`
recover the ordinary results by existentially quantifying the tree.

`Exact.Certificate.request_iff` covers a prepared request before
the supplier responds. It equates `Exact.Asks` with a raw
`Marked.Observes` prefix, preserving its public reply history,
next target, arguments, memory and provider state. A prefix ending
inside a retained helper uses `Exact.Paths.Reach`. Completed calls
contribute their full public trees and intermediate states. A descent
keeps the current call pending and follows its selected helper.
`Exact.Certificate.prefix_iff` identifies the same finite sequence
of responses and descents in the selected graph.
`Exact.Certificate.located` provides the reached physical frame and
a `Provider.Prefix` from the actual invocation.

`Exact.Certificate.interruptions` supplies a full account of
faults and blocked requests. Its `origin_iff` identifies the
prepared request, operands and previous public responses at each
depth. Its `blocked_iff` equates a lexical interruption with a
reached `Provider.Prefix` admitting no step with the same memory
and host state. A text comparison needs both byte regions and an
indexed exchange needs the prescribed operands. A native request
needs a reply at its particular inputs. An opaque local worker
can supply a blocked execution or an explicit Core fault.

At an explicit fault, `fault_iff` gives the same diagnostic and
host state. `unwind_iff` locates its origin in the opaque worker
with its own fault execution and memory. Replaying the lexical
events identifies each pending caller, its prior replies and the
operands passed to its callee. `Interruption.Unwind.paired` gives
the corresponding held frames, innermost first. `Handoff.left`
gives the value of every saved slot after the transferred operands
have left. The final memory applies `ParallelReturn.unwind` to
these frames in that order, starting from the supplier’s memory.
`Exact.InertCallers` checks the slots left in each caller at a
potentially faulting call. When these slots are inert,
`Exact.Certificate.fault_iff` equates the physical fault and
its entire final memory with the lexical request followed by
its supplier’s fault. `Provider.Execution.fault_potential`
justifies limiting the check to the inferred fault set.

`Exact.Certificate.ordered_fault` reconstructs final memory when
a suspended caller retains live owners. `Exact.Disposition.Valid`
checks that binding order from the source body and its previous
public replies matches the deployed release order. After a
supplier faults, its final memory passes through these releases
from the innermost caller outward. The checker covers direct
lexical paths and outstanding duties at implicit finalizers.

For suspended callers holding resources, `Exact.Custody.reserves`
computes the quantity at each owner identity, host handle and
storage capacity. Each caller starts with its original inputs
and allocator state. At the pending call, earlier receipts and
the transferred arguments leave precisely the reserved amounts.
`Exact.Certificate.receipts_iff` checks this account against the
actual inventories in caller order. It assumes ordinary frame
storage, enough capacity for the supplied inputs and native
replies accounting for the assets they receive. When each caller
holds at most one distinct ID of each kind, `Custody.exact_iff`
also identifies the order of all receipts. In the nested lease
case in `checks/LexicalOwned.lean`, the inner invocation holds
owner 1 and its caller holds owner 0. The provider’s explicit
fault records their release in the order `[1,0]`.

`ViveProofs.Ownership.Divergence.lexical_iff` equates lexical
may-divergence with the existence of an infinite serial Reference
instruction stream from the same inputs. It follows an infinite
sequence of responses and descents, or reaches an opaque local
worker that supplies its own infinite execution. Native replies
are atomic and may be nondeterministic. The source predicate also
admits an infinite search for the next action. Certification
establishes that this search finishes at every retained focus.

`Exact.Tree.demands` lists the opaque transitions in execution order.
Each has the name and arguments, the states at the call, the outcome,
the public role vector and both resumed states. For two graphs
checked against the same lexical program, `Exact.Family.relink_iff`
gives the necessary and sufficient condition for replaying a tree
from the same inputs. The second supply must admit every transition
on that list. `Exact.Family.relink_unique` gives a unique completed
tree when those replies are fixed at their recorded inputs.
`Exact.Family.comparison` and `Exact.Difference.location` identify
a first differing opaque reply with the same target, arguments,
memory and host state if the completed results or trees differ.
`Exact.Certificate.deterministic` derives uniqueness from a
single-valued native oracle. `Provider.Execution.comparison` gives
the corresponding property for a shared physical program and its
prepared native calls, including executions ending in faults.
-/
namespace ViveProofs.Ownership.Lexical
open Vive.Core Reference Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical
open FrameOccupancy.Composition (Inputs)

structure Certificate (input : Checked) (catalog : Catalog) (root : String) where
  graph : Checked
  named : Selection.Names
  prepared : input.prepareRoots root = .ok (graph,named)
  family : Owned.Certificate catalog graph named root

def certify (input : Checked) (catalog : Catalog) (root : String) : Result (Certificate input catalog root) :=
  match prepared : input.prepareRoots root with
  | .error why => .error why
  | .ok (graph,named) => do
    return ⟨graph,named,prepared,← Owned.certifyProgram catalog graph named root⟩

theorem Certificate.backward (cert : Certificate input catalog name)
    (inputs : Inputs cert.graph.records cert.family.worker.decl args)
    (provider : Provider.Supplies cert.graph oracle (Typed.Reply cert.graph.records))
    (run : Provider.Execution cert.graph policy oracle (Machine.frame cert.family.worker args) [] m h (.returned ok slots) n k) :
    Owned.Produces (Owned.program catalog cert.named cert.graph.records)
      (Owned.External cert.graph policy oracle) name args m h ok slots n k :=
  cert.family.backward inputs provider run

def Certificate.equivalence (cert : Certificate input catalog name) :
    Result (Owned.Exact.Certificate catalog cert.graph cert.named name) :=
  Owned.Exact.upgrade cert.family

end ViveProofs.Ownership.Lexical
