-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State

/-! An allocation can be declined by the policy or denied by its
physical bank identity. An issued owner is visible in both new frames. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}

private theorem effects (both : Together masks (.ok l) (.ok r)) :
    l.pc = r.pc ∧ l.mem = r.mem ∧ Agree (masks l.pc) l.slots r.slots := by
  cases both
  exact ⟨rfl,rfl,by assumption⟩

private theorem size (i : Nat) : (Banks.issue ls i w s).1.size = ls.size := by
  unfold Banks.issue
  split <;> simp

theorem allocation (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step op y n)) (site₂ : b.proc.code[pc]? = some (.step op' y n))
    (lhs : Banks.Allocates a.proc.decl op d true) (rhs : Banks.Allocates b.proc.decl op' d true)
    (mark : Allocated (positions p a.proc b.proc pc) (positions p a.proc b.proc) d y n)
    (local_ : Local (positions p a.proc b.proc pc) (positions p a.proc b.proc) (validated p names a.proc pc) (.step op y n) (.step op' y n))
    (facts : Holds (validated p names a.proc pc) s) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  have may : MayDeny op := by cases lhs <;> constructor
  have fall : op'.canTakeFailure := by cases rhs <;> rfl
  unfold Moves
  rw [Banks.alloc_tick site₁ lhs,Banks.alloc_tick site₂ rhs,Banks.read_key live.banks]
  split
  · exact .next path (live.keep (live.past.next (.denied site₁ may)) (live.here.taken site₂ fall false)
      (live.agree.widen mark.1) rfl rfl)
  simp only [↓reduceIte]
  have pair := local_.step (mem := w.memory) (policy := policy) facts live.agree
  cases one : runOp policy s w.memory op <;> cases two : runOp policy t w.memory op' <;>
    simp only [perform,one,two,Except.map] at pair
  · exact .error
  · cases pair
  · cases pair
  rename_i u v
  obtain ⟨go,mem,agree⟩ := effects pair
  dsimp only at go mem agree
  have ok : (positions p a.proc b.proc (if u.ok then y else n)).visible d := by
    cases u.ok <;> first | exact mark.2.1 | exact mark.2.2
  have labels := Banks.issue_eq (w := {w with memory := u.mem}) live.banks (slot agree ok)
  have next := live.here.next site₂ (runOp_successor two)
  rw [←go] at next
  simp only [Except.toOption,Option.bind,←mem,←go,←labels.2]
  exact .next path ⟨live.past.next (.op site₁ one),next,agree,(size d).trans live.width,labels.1⟩

end Vive.Compiler.Optimization.Scheduled
