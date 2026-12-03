-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Paths

/-! Induct through the uninterrupted prefix. The final path completes
    the request or realizes its first bounds, width, stop or cast error.
    Its memory already includes the writes of every earlier iteration. -/
namespace Vive.Core.Reference.Library.Bytes.Walk
open Adapter Symbolic

private theorem setup (h : Paths p q l) (r : Request) :
    ∃ saved, Leads p r.policy h.start.cost.fixed (Machine.frame q r.args) r.mem (l.entry q r 0 saved) r.mem := by
  let d := Point.start r #[]
  obtain ⟨saved,proof⟩ := h.start.reaches d
  simp only [readerEnv,Layout.atIndex] at proof
  exact ⟨saved,proof⟩

private theorem last (r : Request) :
    (if r.reason.writes then r.paint (r.completed+1) else r.paint r.completed) = r.final := by
  unfold Request.final Request.written
  split <;> rfl

private theorem loop (h : Paths p q l) (r : Request) (upto : i+n = r.completed) (saved : Slots) :
    Returns p r.policy (h.lap.cost.fixed*(n+1)) (l.entry q r i saved) (r.paint i) r.result.isSome r.out r.final := by
  have lap (i) (visited : i ≤ r.completed) (saved : Slots) :=
    h.lap.proves 0 h.lap.cost.fixed (Nat.le_refl _) (r.path i) (Point.step r saved visited)
  induction n generalizing i saved with
  | zero =>
    have eq : i = r.completed := by omega
    subst i
    have finish := lap _ (Nat.le_refl _) saved
    dsimp only at finish
    rw [if_neg (show ¬(r.path r.completed).continues from r.stopped.2.1)] at finish
    rw [Nat.zero_add,Nat.mul_one,←last r]
    exact finish
  | succ n ih =>
    have here : i < r.completed := by omega
    have carry := lap i (Nat.le_of_lt here) saved
    dsimp only at carry
    rw [if_pos (r.stopped.2.2 i here)] at carry
    obtain ⟨next,go⟩ := carry
    rw [Nat.mul_succ,Nat.add_comm]
    exact go (ih (i := i+1) (by omega) next)

abbrev Certificate (p : Checked) (q : CheckedProc) := Implementation Request.call p q

private def Paths.prove (h : Paths p q l) : Certificate p q where
  cost := ⟨h.start.cost.fixed+h.lap.cost.fixed,h.lap.cost.fixed⟩
  executes r := by
    obtain ⟨saved,go⟩ := setup h r
    have done := go (loop h r (Nat.zero_add _) saved)
    simp only [Call.runs,Request.call,Cost.bound]
    rw [Nat.mul_succ] at done
    rw [Nat.add_assoc,Nat.add_comm h.lap.cost.fixed]
    exact done

/-- Infer the head from the unsigned counter test and check the
    instructions on every path, including each linked invocation. -/
def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  for i in [:q.code.size] do
    if let .step (.cmp .lt (.reg j) _) .. := q.code[i]! then
      if let some l := Layout.infer? p q i j then
        if let some proof := paths? p q l then return proof.prove
  none

theorem Certificate.exec (proof : Certificate p q) (r : Request) (enough : proof.cost.bound r.completed ≤ fuel) :
    Returns p r.policy fuel (Machine.frame q r.args) r.mem r.result.isSome r.out r.final ∧
      Edited r.view r.mem r.final (r.contents r.written) :=
  ⟨(proof.executes r).extend enough,r.edited⟩

end Vive.Core.Reference.Library.Bytes.Walk
