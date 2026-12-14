-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Declarations
import ViveProofs.Optimization.Naming.Availability.Labels

/-! Call reads consist of live incoming actuals and the registers of preflight windows. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
namespace Calls

private theorem supplied {ps : List (Nat × Slot)} (uses : ∀ x ∈ ps, a x.1 = x.2.live)
    (h : ReadsOf e a) : ReadsOf (ps.foldl (formal pc q) e) a := by
  induction ps generalizing e with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,s⟩ := x
    rw [List.foldl_cons]
    apply ih (fun x mem => uses x (List.mem_cons_of_mem _ mem))
    intro j hit
    rw [reads] at hit
    split at hit
    · rename_i active
      rcases List.mem_insert_iff.mp hit with rfl | hit
      · exact (uses _ List.mem_cons_self).trans active
      exact h j hit
    exact h j hit

private theorem number_reads (uses : ∀ i ∈ Traversal.registers x, a i = true)
    (h : ReadsOf e a) : ReadsOf (e.readArg x) a := by
  cases x
  · exact h
  intro j hit
  rcases List.mem_insert_iff.mp hit with rfl | hit
  · exact uses j List.mem_cons_self
  exact h j hit

private theorem guarded {ws : List CallWindow} (uses : ∀ w ∈ ws, ∀ i ∈ Traversal.windowRegisters w, a i = true)
    (h : ReadsOf e a) : ReadsOf (ws.foldl SiteEffects.window e) a := by
  induction ws generalizing e with
  | nil => exact h
  | cons x xs ih =>
    have one := uses x List.mem_cons_self
    rw [Traversal.windowRegisters,List.forall_mem_append] at one
    rw [List.foldl_cons]
    exact ih (fun x mem => uses x (.tail _ mem)) (number_reads one.1 (number_reads one.2 h))

theorem required (types : calls.get! name = signature q) (arity : args.length = q.args.length)
    (uses : Actuals (mark f) q args) (need : Needs f (.call name ts args ws)) :
    ReadsOf (footprint deferred pc (.step (.call name ts args ws) y n) rets clean calls (fun _ => [])) (mark f) := by
  rw [formula types arity]
  refine guarded ?_ (supplied uses (by simp [ReadsOf,SiteEffects.start]))
  intro w mem i reg
  apply (present _).mpr
  apply need.2
  rw [Traversal.calling]
  exact List.mem_flatMap.mpr ⟨w,List.mem_reverse.mpr mem,reg⟩

end Calls

end ViveProofs.Optimization.Naming.Availability
