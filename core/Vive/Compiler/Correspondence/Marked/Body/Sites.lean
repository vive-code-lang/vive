-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Journey

/-!
# A refused marked binding at any lexical site

Earlier plain computations and loop visits contribute their actual
replies and enrollment receipts. If the selected exit is a refused
marked acquisition, the remaining suffix is exactly its current
cleanup stack. Prior edits are reflected in the held values.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

private theorem Journey.defined (run : Journey env ports script calls events final) : ∀ why, script ≠ .unsupported why := by
  intro _ eq
  subst script
  cases run

theorem Journey.adoption {s : State}
    (run : Journey env ports ((adoptValue name ty finish pol value).run s k) calls events final) :
    ∃ key o later, value = .owner key ∧ s.pending.lookup key = some o ∧ o.ty = ty ∧
      let before := s.remove key
      let duty := Duty.mk o.owner finish pol
      before.pending.lookup name.toSite.key = none ∧
      events = .adopted ((enrollment before name ty duty).receipt env) :: later ∧
      Journey env ports (k () (before.adopt name ty duty)) calls later final := by
  obtain ⟨key,o,rfl,held,kind,fresh⟩ := adoptValue_source run.defined
  have next := adoptValue_installs (finish := finish) (pol := pol) (k := k) held kind fresh
  dsimp only at next
  rw [next] at run
  cases run with
  | enroll more => exact ⟨_,_,_,rfl,held,kind,fresh,rfl,more⟩

/-- A refusal installs no duty. At settlement the current loans
precede the current terminal stack. Both are taken from the state
at the refusal site. -/
theorem Journey.declined {s : State} {k : α → State → Script}
    (run : Journey env ports ((leave site .acquisition (.error value)).run s k) calls events final) :
    s.canLeave (.error value) ∧ events = [] ∧
      final = ⟨env,ports,.cleanup site .acquisition (s.loans.map Duty.release ++ s.terminals) (.error value),calls⟩ := by
  by_cases can : s.canLeave (.error value)
  · rw [leave_duties can] at run
    cases run
    exact ⟨can,rfl,rfl⟩
  · simp [leave,can] at run
    cases run

def Conclusion.Refusal (last : Conclusion) (ok : Bool) (out : Slots) :=
  ∀ site duties primary, last.exit_ = .cleanup site .acquisition duties (.error primary) →
    let pending := duties.map (·.held last.tape)
    Finalized pending last.suffix ∧ ∀ w, primary.value last.tape = some (.word w) → ReadableReplies pending last.suffix →
      Published last.ports ok out (carried pending last.suffix (some w))

theorem Conclusion.refusal (last : Conclusion) (settled : last.Settled ok out) : last.Refusal ok out := by
  intro site duties primary reached
  unfold Settled at settled
  rw [reached] at settled
  exact ⟨settled.1,fun _ value read => settled.2 _ (.error value) read⟩

theorem Certificate.acquisitions (cert : Certificate c q scope) (count : args.size = q.decl.args.length)
    (run : Provider.Execution p policy_ oracle (Machine.frame q args) [] m h (.returned ok out) n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    ∃ calls events final, History p policy_ oracle q 0 (entrySlots q args) m h calls ok out n k ∧
      Journey ⟨entrySlots q args,calls⟩ cert.body.ports cert.body.script calls events final ∧
      actions events ++ final.suffix = calls ∧ final.Settled ok out ∧ final.Refusal ok out := by
  obtain ⟨calls,seen⟩ := History.ofExecution run
  obtain ⟨events,final,way,done⟩ := accounted (cert.checked.allows count seen included) rfl
  exact ⟨calls,events,final,seen,way,way.history,done,final.refusal done⟩

end Vive.Compiler.Correspondence.Marked.Body
