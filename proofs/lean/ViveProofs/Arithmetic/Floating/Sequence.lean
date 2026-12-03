-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Completion
import Vive.Core.Reference.FrameOccupancy.Ready.Scalar
import Vive.Core.Reference.FrameOccupancy.Scalar

/-!
# VC-007 · Sequences of floating-point operations

A straight-line sequence has a successful return after its last
operation. An oversized bit import can return on the refusal edge.
`Evaluation` interprets the operations in order from their original
operand slots. Each step writes its result, allowing later operations
to observe the bits chosen there.

`Path` matches the sequence to the selected procedure's actual program
counters. Physical input facts establish readiness and propagate each
written type to the next instruction. `Path.total` gives a mathematical
evaluation for every matching input frame. `Path.exec` connects this
evaluation to interpreter execution with a linear fuel bound.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference
open FrameOccupancy.Composition (Facts Matches ScalarInputs scalarPlace)
namespace Sequence

abbrev Action := Nat × ScalarInstr
abbrev Choose := Prediction → Option Value → Prop

/-- Interpret a sequence using the specified choice at each result. -/
inductive Evaluation (choose : Choose) : List Action → Slots → Bool → Slots → Prop where
  | done : Evaluation choose [] slots true slots
  | refuse (inputs : Inputs slots op pred) (fail : choose pred none) :
      Evaluation choose ((dst, op) :: rest) slots false slots
  | next (inputs : Inputs slots op pred) (ok : choose pred (some datum))
      (tail : Evaluation choose rest (write slots dst (some datum)) result out) :
      Evaluation choose ((dst, op) :: rest) slots result out

theorem Evaluation.allows (v : Evaluation Prediction.reference code slots ok out) :
    Evaluation Prediction.permitted code slots ok out := by
  induction v with
  | done => exact .done
  | refuse i r => exact .refuse i (Prediction.allows r)
  | next i r _ ih => exact .next i (Prediction.allows r) ih

theorem Evaluation.unique (v : Evaluation Prediction.reference code slots ok out)
    (other : Evaluation Prediction.reference code slots ok' out') : ok = ok' ∧ out = out' := by
  have same {s op pred pred' a b} (i : Inputs s op pred) (j : Inputs s op pred')
      (r : pred.reference a) (r' : pred'.reference b) : a = b := by
    cases i.unique j
    exact Prediction.unique i.valid r r'
  induction v generalizing ok' out' with
  | done => cases other; exact ⟨rfl, rfl⟩
  | refuse i r =>
    cases other with
    | refuse => exact ⟨rfl, rfl⟩
    | next j r' => cases same i j r r'
  | next i r _ ih =>
    cases other with
    | refuse j r' => cases same i j r r'
    | next j r' tail =>
      cases Option.some.inj (same i j r r')
      exact ih tail

/-- Every possible refusal goes to a failure return. The success path
    performs all remaining operations and terminates. -/
inductive Path (q : CheckedProc) (rs : List Record) : Nat → Facts → List Action → Prop where
  | done (site : q.code[pc]? = some (.ret true)) : Path q rs pc row []
  | step (site : q.code[pc]? = some (.step (.scalar dst op) yes no)) (fp : floating op)
      (ready : ScalarInputs rs row op) (bound : dst < row.size)
      (fail : ScalarInstr.canTakeFailure op → q.code[no]? = some (.ret false))
      (next : Path q rs yes (row.set! dst (scalarPlace rs row op)) rest) :
      Path q rs pc row ((dst, op) :: rest)

theorem Path.total (path : Path q rs pc row code) (matched : Matches rs args row slots) :
    ∃ ok out, Evaluation Prediction.reference code slots ok out := by
  induction path generalizing slots with
  | done => exact ⟨true, slots, .done⟩
  | step site fp ready _ _ _ ih =>
    obtain ⟨v, h⟩ := matched.scalarResult ready
    obtain ⟨pred, inputs, ref⟩ := (scalarResult_iff fp).mp h
    cases v with
    | none => exact ⟨false, slots, .refuse inputs ref⟩
    | some datum =>
      obtain ⟨ok, out, tail⟩ := ih (matched.put _ (matched.scalar h))
      exact ⟨ok, out, .next inputs ref tail⟩

private theorem exec_ret (site : q.code[pc]? = some (.ret ok)) :
    Machine.exec p policy (n + 1) ⟨q, pc, slots⟩ [] mem = .ok (.returned ok slots, mem) := by
  simp [Machine.exec, Machine.advance, site, bind, Except.bind, pure, Except.pure]

private theorem exec_step (inputs : Inputs slots op pred) (ref : pred.reference v)
    (site : q.code[pc]? = some (.step (.scalar dst op) yes no)) :
    Machine.exec p policy (n + 1) ⟨q, pc, slots⟩ [] mem =
      Machine.exec p policy n (successor ⟨q, pc, slots⟩ dst yes no v) [] mem := by
  have ran := inputs.advance (p := p) (policy := policy) (mem := mem) (stack := [])
    (f := ⟨q, pc, slots⟩) ref site
  rw [Machine.exec, ran]
  rfl

/-- The interpreter takes at most one step per action plus the return.
    The exit and every slot are exactly as specified by the evaluation. -/
theorem Path.exec (path : Path q rs pc row code) (ev : Evaluation Prediction.reference code slots ok out)
    (extra : Nat) :
    Machine.exec p policy (extra + code.length + 1) ⟨q, pc, slots⟩ [] mem =
      .ok (.returned ok out, mem) := by
  induction path generalizing slots ok out with
  | done site =>
    cases ev
    exact exec_ret site
  | step site _ _ _ fail _ ih =>
    cases ev with
    | refuse i r =>
      rw [exec_step i r site]
      exact exec_ret (fail (scalar_refused (i.result_iff.mpr r)))
    | next i r tail =>
      rw [exec_step i r site]
      exact ih tail

private theorem choice_none (allow : Prediction.permitted pred none) : pred.reference none := by
  cases pred with
  | fixed => exact allow
  | rounded => obtain ⟨_, bad, _⟩ := allow; contradiction

private theorem ending (site : q.code[pc]? = some (.ret ok)) :
    Completion p policy oracle ⟨q, pc, slots⟩ [] mem host result final state ↔
      result = .returned ok slots ∧ final = mem ∧ state = host :=
  completion_return (f := ⟨q, pc, slots⟩) site

/-- Mathematical evaluations with a choice of quiet NaN at each
    arithmetic result give exactly the permitted machine completions. -/
theorem Path.completion_iff (path : Path q rs pc row code) :
    Completion p policy oracle ⟨q, pc, slots⟩ [] mem host result final state ↔
      ∃ ok out, Evaluation Prediction.permitted code slots ok out ∧
        result = .returned ok out ∧ final = mem ∧ state = host := by
  induction path generalizing slots with
  | done site =>
    rw [ending site]
    constructor
    · exact fun h => ⟨true, slots, .done, h⟩
    · rintro ⟨_, _, ev, h⟩
      cases ev
      exact h
  | step site fp _ _ fail _ ih =>
    rw [Floating.completion_iff (f := ⟨q, _, slots⟩) fp site]
    constructor
    · rintro ⟨pred, v, i, c, rest⟩
      cases v with
      | none =>
        have refused := fail (scalar_refused (i.result_iff.mpr (choice_none c)))
        exact ⟨false, slots, .refuse i c, (ending refused).mp rest⟩
      | some x =>
        obtain ⟨ok, out, ev, h⟩ := ih.mp rest
        exact ⟨ok, out, .next i c ev, h⟩
    · rintro ⟨_, _, ev, h⟩
      cases ev with
      | refuse i c =>
        have refused := fail (scalar_refused (i.result_iff.mpr (choice_none c)))
        exact ⟨_, none, i, c, (ending refused).mpr h⟩
      | next i c tail =>
        exact ⟨_, _, i, c, ih.mpr ⟨_, _, tail, h⟩⟩

private def failEdge? (q : CheckedProc) (op : ScalarInstr) (no : Nat) :
    Option (PLift (ScalarInstr.canTakeFailure op → q.code[no]? = some (.ret false))) :=
  if ref : ScalarInstr.canTakeFailure op then
    match q.code[no]? with
    | some (.ret false) => some ⟨fun _ => rfl⟩
    | _ => none
  else some ⟨fun h => (ref h).elim⟩

/-- Follow the success path and validate the failure exit wherever
    required. A cycle cannot form a finite path to a return. -/
def read (q : CheckedProc) (rs : List Record) :
    Nat → (pc : Nat) → (row : Facts) → Option {code // Path q rs pc row code}
  | 0, _, _ => none
  | n + 1, pc, row =>
    match site : q.code[pc]? with
    | some (.ret true) => some ⟨[], .done site⟩
    | some (.step (.scalar dst op) yes no) =>
      if h : floating op ∧ ScalarInputs rs row op ∧ dst < row.size then do
        let fail ← failEdge? q op no
        let tail ← read q rs n yes (row.set! dst (scalarPlace rs row op))
        return ⟨_, .step site h.1 h.2.1 h.2.2 fail.down tail.property⟩
      else none
    | _ => none

end Sequence

end ViveProofs.Arithmetic.Floating
