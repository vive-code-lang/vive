-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Fixed

/-! A call writes both exit definitions for each actual except a shared reference or a retained input. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
private theorem backward {xs : List α} {q : α → Prop} {step : α → SiteEffects → Id (ForInStep SiteEffects)}
    (end_ : Keeps i (forIn xs initial step).success)
    (one : ∀ x s, ∃ t, step x s = .yield t ∧ (Keeps i t.success → Keeps i s.success ∧ q x)) :
    Keeps i initial.success ∧ ∀ x ∈ xs, q x := by
  induction xs generalizing initial with
  | nil => exact ⟨end_,by simp⟩
  | cons a xs ih =>
    obtain ⟨t,eq,back⟩ := one a initial
    rw [List.forIn_cons,eq,Id.bind_eq] at end_
    obtain ⟨h,tail⟩ := ih end_
    obtain ⟨start,current⟩ := back h
    exact ⟨start,List.forall_mem_cons.mpr ⟨current,tail⟩⟩

theorem Untouched.call (h : Untouched d calls retained pc (.step (.call name ts args windows) y n) i)
    (arg : args[(j : Nat)]? = some i) : ((calls.get! name)[j]!).sharedReference ∨ j ∈ retained name := by
  have kept := h.1
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq] at kept
  obtain ⟨prev,_⟩ := backward (q:=fun _ => True) kept (by
    intro w e
    refine ⟨_,rfl,?_⟩
    simp only [List.forIn_cons,List.forIn_nil,Id.bind_eq,Id.pure_eq]
    cases w.start <;> cases w.count <;> exact fun h => ⟨h,trivial⟩)
  let good := fun x : Nat × Nat => i = x.1 → ((calls.get! name)[x.2]!).sharedReference || (retained name).contains x.2
  obtain ⟨_,all⟩ := backward (q:=good) prev (by
    rintro ⟨k,v⟩ e
    dsimp only
    cases ((calls.get! name)[v]!).input <;>
      cases allowed : (((calls.get! name)[v]!).sharedReference || (retained name).contains v)
    all_goals refine ⟨_,rfl,?_⟩
    all_goals simp only [List.forIn_cons,List.forIn_nil,Id.bind_eq,Id.pure_eq,SiteEffects.read,SiteEffects.write,good,allowed,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,keeps_cons]
    all_goals simp [and_comm])
  have mem : (i,j) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using arg)
  simpa [good] using all (i,j) mem rfl

end ViveProofs.Optimization.Naming
