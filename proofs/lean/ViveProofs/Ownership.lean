-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Graph
import Vive.Compiler.Correspondence.Marked.Body.Sites
import ViveProofs.Ownership.Operations
import ViveProofs.Ownership.Lexical
import ViveProofs.Ownership.Results.HostInputs
import ViveProofs.Ownership.Termination

/-!
# Source ownership and settlement, S-OWNER-001 through S-OWNER-016

The ordinary reader covers the opaque owners, helper modes and view-tied
terminals of S-OWNER-001 through S-OWNER-007. For private whole-operation
forwarding and continuation roles in S-OWNER-008 through S-OWNER-011,
see `ViveProofs.Ownership.Operations`. `ViveProofs.Ownership.Lexical`
interprets source helpers recursively and traces memory through the
complete invocation. `ViveProofs.Ownership.Termination` derives
strong normalization for finite call hierarchies and ranked loops.

The ordinary `certifyBody` reader follows each live nominal resource
through acquisition, borrow, edit, taking calls, return and modeled
trap. The taking operands transfer together, after the last operand
has been evaluated. `Marked.Body.State.transferredPrefix` identifies
the surviving duties and `give_once` checks the nominal identity at
return. `ownerLifecycle` reports this local claim for unmarked bodies.

Opening a product or the active arm of a variant installs all its
owning fields before evaluating scalar guards. `Marked.Body.State.installed`
gives their order. On a trap the protocol visits the aggregate's
owning fields in reverse declaration order, recursively resolving
active tags. `Marked.Unwind.finalized` gives their ordered values on
a return. `Marked.Body.Issues.unwindRequest` identifies the next
terminal after the observed cleanup replies with only the tags
encountered so far.

A captured host record projects its fields in declaration order.
`Marked.Atom.element_value` gives the indexed item or refusal on a
valid captured slice. The index expression can transfer an owner
while the slice remains live. An earlier refused projection still
carries the whole owner stack into cleanup.

For successive top-level matches, `Marked.Series.pieces_exact`
recovers the full source body by concatenating its checked pieces.
`Series.Certificate.performs` gives the observation in one of these
pieces, with the exact assigned bindings at every preceding join.
The later proof applies to each earlier outcome that reaches it.

At a recurrent `while` condition, `Marked.Body.Procedure.visits`
decomposes an observation into complete visits and a final phase
under the same procedure contract. Every completed visit consumes a
physical transition. `Marked.Observes.sized` counts those transitions
in the caller frame, including silent steps between calls. `Marked.Body.handoff_preserves` gives the
exact current owner values, nominal roles and policies, in order,
across the checked assignment. The validator checks any shared homes
and range bounds used at the first entry and each backedge. These
theorems describe finite prefixes, including the request preceding a
suspended provider. `Marked.Body.count_preserves` gives the exact
increment and retained endpoint for a counted loop carrying an owner.
The separate counted profile also bounds complete visits by the captured
endpoint. `Marked.Body.Issues.copiedWord` identifies the exact element
reference released after copying its word from a successful iterator
reply.

The `markedAcquisition` report gives the number of binding sites in
the whole-body certificate as `siteAcquisitions`. Its
`leadingAcquisitions` field counts the separately checked prefix.
These counts describe the authored syntax. The number of visits to
a site depends on the execution.

`Marked.Body.Certificate.acquisitions` describes a completed
serial return, including a marked acquisition after an earlier
expression or inside a loop. `Journey` records the caller's direct
replies and successful bindings in order, including each completed
loop visit. `Journey.history` reconstructs the physical history from
those replies and the final settlement suffix. `Journey.adoption`
gives the source name, nominal type, value transferred from its
provisional place, finalizer and policy. The new duty heads the
existing terminal stack, as specified by `receipt_stack`.
`Enrollment.fromReply` identifies the value of a duty read from
a given reply position. `Journey.declined` identifies the current
loans and terminals at a refused site. The source leaves that site
without installing a duty. `Conclusion.refusal` gives the exact
ordered cleanup and the carried error when the active word payloads
are readable. Each terminal receives the value held at that point.

Suppose a function starts with consecutive `using keep` or `using replace`
bindings. At the first refused acquisition, the caller settles the owners
that preceding acquisitions actually returned. The selected Core worker
calls each designated finalizer with its owner's value in reverse order.
The returned error folds the policies over the primary and subsequent
replies. A malformed active word takes the trap continuation.

`certify` reads the prefix from a selected definition and validates its
protocol against the allocated worker. The profile here uses direct split
providers and scalar inputs and errors. It covers partial acquisition and
the resulting cleanup through a completed serial return. Names and reply
projections come from resolved declarations and provider interfaces. The
all-acquired body has its own `certifyBody` reader. Each completed
history records direct calls, nominal releases and the implicit
terminals at its exit. `Marked.Body.Issues.residentsFirst` locates the
releases of active loans before the first such terminal. This covers explicit errors, postfix
propagation and guard traps within the supported statement bodies.
`certifyWorkers` checks all marked bodies in one selected graph. With
`.owners` it covers every retained brace worker whose expressions,
parameters or result involve an owner, including those with no marks.
The `ownerWorkers` claim lists exactly these workers.
Its theorems apply at each prepared call and each reached worker
return, even while a caller is suspended. The counted protocol checks the
initial frame and the transfer of each live binding between iterations.
Physical provider effects have separate obligations.
See `checks/Ownership.lean` for the real clients.
-/

namespace ViveProofs.Ownership

open Vive.Core Reference Vive.Compiler.Correspondence

structure Selection (input : Checked) (catalog : Catalog) (root : String) where
  graph : Checked
  named : Vive.Compiler.Correspondence.Selection.Names
  prepared : input.prepareRoots root = .ok (graph, named)
  authored : Expression.Source
  sourceAt : Whole.read catalog named root = .ok (some (.value authored))
  proc : CheckedProc
  selected : graph.findProc? root = some proc

def Selection.source (s : Selection input catalog root) := Marked.selectProviders s.named s.authored

private def select (input : Checked) (catalog : Catalog) (root : String) : Result (Selection input catalog root) := do
  match prepared : input.prepareRoots root with
  | .error why => throw why
  | .ok (graph, named) =>
    match found : Whole.read catalog named root with
    | .error why => throw why
    | .ok (some (.value value)) =>
      match selected : graph.findProc? root with
      | none => throw s!"missing worker '{root}'"
      | some proc => return ⟨graph, named, prepared, value, found, proc, selected⟩
    | _ => throw s!"'{root}' requires a retained brace body"

structure Certificate (input : Checked) (catalog : Catalog) (root : String) extends Selection input catalog root where
  prefix_ : Marked.Certificate (Marked.selectProviders named authored) proc

def certify (input : Checked) (catalog : Catalog) (root : String) : Result (Certificate input catalog root) := do
  let s ← select input catalog root
  return ⟨s, ← Marked.certify s.source s.proc⟩

structure Body (input : Checked) (catalog : Catalog) (root : String) extends Selection input catalog root where
  protocol : Marked.Body.Certificate (Marked.selectProviders named authored) proc (some graph)

/-- Validate the entire marked procedure through the return or cleanup point. -/
def certifyBody (input : Checked) (catalog : Catalog) (root : String) : Result (Body input catalog root) := do
  let s ← select input catalog root
  return ⟨s, ← Marked.Body.certify s.source s.proc (some s.graph)⟩

/-- Split a completed invocation at its lexical return or failure. The
ordered cleanup starts with the duties held there, including the updates
from calls that have already returned. -/
theorem Body.execution (body : Body input catalog root) (count : args.size = body.proc.decl.args.length)
    (run : Provider.Execution body.graph policy oracle (Machine.frame body.proc args) [] m h (.returned ok out) n k) :
    ∃ trace, Marked.History body.graph policy oracle body.proc 0 (entrySlots body.proc args) m h trace ok out n k ∧
      Marked.Body.Responds ⟨entrySlots body.proc args, trace⟩
        body.protocol.body.script body.protocol.body.ports ok out :=
  body.protocol.execution count run

open Marked (Exchange Succeeded Tape acquired Requested Finalized ReadableReplies Published carried)

/-- For each first refusal in the authored acquisition prefix, all prior
acquisitions receive the specified arguments. The failed acquisition
creates no duty. The subsequent calls pair exactly with the prior
successes in reverse order, including the particular owner values.
If the active payloads have word shape, the policy fold determines
whether the exit carries an error word or reports a trap. -/
def PartialFailure (plan : Marked.Prefix) (start : Slots) (trace : List Exchange)
    (ok : Bool) (out : Slots) : Prop :=
  ∀ before refusal tail a, trace = before ++ refusal :: tail →
    plan.scopes[before.length]? = some a → Succeeded before → refusal.ok = false →
    let env := Tape.mk start trace
    let pending := (acquired plan.scopes before).reverse
    (∀ b ∈ plan.scopes.zip before, Requested env b.1 b.2) ∧ Requested env a refusal ∧
      Finalized pending tail ∧
      (a.error.Readable refusal → ReadableReplies pending tail →
        Published plan.ports ok out (carried pending tail (a.error.decode refusal)))

/-- The contract holds for every ordered call history of the actual worker. -/
theorem Certificate.partialFailure (c : Certificate input catalog root)
    (count : args.size = c.proc.decl.args.length)
    (ran : Marked.History c.graph policy_ oracle c.proc 0 (entrySlots c.proc args) m h trace ok out n k) :
    PartialFailure c.prefix_.plan (entrySlots c.proc args) trace ok out := by
  intro before refusal tail a eq failed earlier no
  subst trace
  obtain ⟨passed, requested, _⟩ := c.prefix_.firstFailure count ran failed earlier no
  exact ⟨passed, requested, c.prefix_.partialOrder count ran failed earlier no,
    c.prefix_.partialOutcome count ran failed earlier no⟩

/-- Every completed ordinary run has such a history. This includes the
refusing Core exit used for a modeled Surface trap. -/
theorem Certificate.execution (c : Certificate input catalog root)
    (count : args.size = c.proc.decl.args.length)
    (ran : Provider.Execution c.graph policy_ oracle (Machine.frame c.proc args) [] m h (.returned ok out) n k) :
    ∃ trace, Marked.History c.graph policy_ oracle c.proc 0 (entrySlots c.proc args) m h trace ok out n k ∧
      PartialFailure c.prefix_.plan (entrySlots c.proc args) trace ok out := by
  obtain ⟨trace, history⟩ := Marked.History.ofExecution ran
  exact ⟨trace, history, c.partialFailure count history⟩

structure Workers (input : Checked) (catalog : Catalog) (root : String) (profile : Marked.Graph.Profile := .marked) where
  graph : Checked
  named : Vive.Compiler.Correspondence.Selection.Names
  prepared : input.prepareRoots root = .ok (graph, named)
  proc : CheckedProc
  selected : graph.findProc? root = some proc
  protocols : Marked.Graph.Certificate catalog named graph profile

def certifyWorkers (input : Checked) (catalog : Catalog) (root : String) (profile : Marked.Graph.Profile := .marked) :
    Result (Workers input catalog root profile) := do
  match prepared : input.prepareRoots root with
  | .error why => throw why
  | .ok (graph, named) =>
    match selected : graph.findProc? root with
    | none => throw s!"missing worker '{root}'"
    | some proc =>
      let scan := Marked.Graph.scan catalog named graph profile
      let proof ← scan.checked
      return ⟨graph, named, prepared, proc, selected, proof.down⟩

/-- On each finite serial prefix from this root, every reached return of
a covered worker follows that worker's authored protocol. Its `actual`
values are those of the entry or dispatch on this invocation stack. -/
theorem Workers.atReturn (w : Workers input catalog root profile) (size : args.size = w.proc.decl.args.length)
    (run : Provider.Prefix w.graph policy oracle w.proc args m₀ h₀ f ks m h)
    (source : Whole.read catalog w.named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.ret ok)) :
    ∃ actual before host trace, ∃ meaning : Marked.Invocation.Meaning,
      Marked.Started w.graph policy oracle w.proc args m₀ h₀ f.proc actual before host ks ∧
      Marked.History w.graph policy oracle f.proc 0 (entrySlots f.proc actual) before host trace ok f.slots m h ∧
      meaning.Read (Marked.selectProviders w.named c) w.graph.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.returned ok f.slots) :=
  w.protocols.atReturn (List.mem_of_find?_eq_some (by simpa using w.selected)) size run source covered fetch

/-- The protocol gives the prepared call's name and arguments before
the provider or child replies. In cleanup `Body.Issues.terminal` locates
the next duty after the already settled owners. -/
theorem Workers.atRequest (w : Workers input catalog root profile) (size : args.size = w.proc.decl.args.length)
    (run : Provider.Prefix w.graph policy oracle w.proc args m₀ h₀ f ks m h)
    (source : Whole.read catalog w.named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall f.slots xs ws = .ok (some (given,parents))) :
    ∃ actual before host trace, ∃ meaning : Marked.Invocation.Meaning,
      Marked.Started w.graph policy oracle w.proc args m₀ h₀ f.proc actual before host ks ∧
      Marked.Observes w.graph policy oracle f.proc 0 (entrySlots f.proc actual) before host trace
        (.request name given) m h ∧
      meaning.Read (Marked.selectProviders w.named c) w.graph.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.request name given) :=
  w.protocols.atRequest (List.mem_of_find?_eq_some (by simpa using w.selected)) size run source covered fetch prepared

/-- A live nominal drop reached in a selected owner worker has the
value of the lexical loan or pending release at this point. -/
theorem Workers.atRelease (w : Workers input catalog root profile) (size : args.size = w.proc.decl.args.length)
    (run : Provider.Prefix w.graph policy oracle w.proc args m₀ h₀ f ks m h)
    (source : Whole.read catalog w.named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.step op y n)) (mark : Marked.releaseAt f.proc op = some slot)
    (available : liveAt f.slots slot = .ok v) :
    ∃ actual before host trace, ∃ meaning : Marked.Invocation.Meaning,
      Marked.Started w.graph policy oracle w.proc args m₀ h₀ f.proc actual before host ks ∧
      Marked.Observes w.graph policy oracle f.proc 0 (entrySlots f.proc actual) before host trace
        (.request .release #[f.slots[slot]!]) m h ∧
      meaning.Read (Marked.selectProviders w.named c) w.graph.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.request .release #[f.slots[slot]!]) :=
  w.protocols.atRelease (List.mem_of_find?_eq_some (by simpa using w.selected)) size run source covered fetch mark available

end ViveProofs.Ownership
