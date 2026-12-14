-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Fixed

/-! A call writes both exit definitions for each actual except a shared reference or a retained input. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
private theorem backward {xs : List α} {q : α → Prop} {step : SiteEffects → α → SiteEffects}
    (end_ : Keeps i (xs.foldl step initial).success)
    (one : ∀ x s, Keeps i (step s x).success → Keeps i s.success ∧ q x) :
    Keeps i initial.success ∧ ∀ x ∈ xs, q x := by
  induction xs generalizing initial with
  | nil => exact ⟨end_,by simp⟩
  | cons a xs ih =>
    obtain ⟨h,tail⟩ := ih end_
    obtain ⟨start,current⟩ := one a initial h
    exact ⟨start,List.forall_mem_cons.mpr ⟨current,tail⟩⟩

theorem Untouched.call (h : Untouched d calls retained pc (.step (.call name ts args windows) y n) i)
    (arg : args[(j : Nat)]? = some i) : ((calls.get! name)[j]!).sharedReference ∨ j ∈ retained name := by
  have kept := h.1
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq,Vive.Analysis.withMembers,Vive.Analysis.Indexed.foldl] at kept
  rw [(windowWrites _ _).1] at kept
  let good := fun x : Nat × Nat => i = x.1 → ((calls.get! name)[x.2]!).sharedReference || (retained name).contains x.2
  obtain ⟨_,all⟩ := backward (q:=good) kept (by
    rintro ⟨k,v⟩ e ok
    unfold SiteEffects.argument at ok
    split at ok
    · rename_i allowed
      split at ok <;> exact ⟨ok,fun _ => allowed⟩
    obtain ⟨apart,rest⟩ := keeps_cons.mp ok
    exact ⟨rest,fun eq => (apart eq).elim⟩)
  have mem : (i,j) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using arg)
  simpa [good] using all (i,j) mem rfl

end ViveProofs.Optimization.Naming
