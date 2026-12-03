-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Whole
import Vive.Compiler.Correspondence.Marked.Outcome

/-!
# S-OWNER-012 through S-OWNER-016 · partial acquisition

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
all-acquired body, faults in callees and physical provider effects have
separate obligations. See `checks/Ownership.lean` for the real clients.
-/

namespace ViveProofs.Ownership

open Vive.Core Reference Vive.Compiler.Correspondence

structure Certificate (input : Checked) (catalog : Catalog) (root : String) where
  graph : Checked
  named : Selection.Names
  prepared : input.prepareRoots root = .ok (graph, named)
  source : Expression.Source
  sourceAt : Whole.read catalog named root = .ok (some (.value source))
  proc : CheckedProc
  selected : graph.findProc? root = some proc
  prefix_ : Marked.Certificate source proc

def certify (input : Checked) (catalog : Catalog) (root : String) : Result (Certificate input catalog root) := do
  match prepared : input.prepareRoots root with
  | .error why => throw why
  | .ok (graph, named) =>
    match found : Whole.read catalog named root with
    | .error why => throw why
    | .ok (some (.value value)) =>
      match selected : graph.findProc? root with
      | none => throw s!"missing worker '{root}'"
      | some proc => return ⟨graph, named, prepared, value, found, proc, selected, ← Marked.certify value proc⟩
    | _ => throw s!"'{root}' requires a retained brace body"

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

end ViveProofs.Ownership
