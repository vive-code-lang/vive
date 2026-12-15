-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Greatest

/-! A worker may retain a formal when a local rule justifies it
    and each forwarded formal has the same permission. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

def RuleOf (s : Summaries) (k : Edge) (xs : List Edge) :=
  ∃ rs, (k.1,rs) ∈ s ∧ (k.2,xs) ∈ rs

theorem flat_iff : (k,xs) ∈ flatten s ↔ RuleOf s k xs := by
  simp only [flatten,List.mem_flatMap,names,List.mem_map]
  constructor
  · rintro ⟨⟨name,rs⟩,m,⟨pos,needs⟩,in_,eq⟩
    cases eq
    exact ⟨rs,m,in_⟩
  · rintro ⟨rs,m,a⟩
    exact ⟨(k.1,rs),m,(k.2,xs),a,rfl⟩

def Contains (p : Available) (needs : List Edge) := ∀ k ∈ needs, p k

def Provides (s : Summaries) (p : Available) (k : Edge) := ∃ xs, RuleOf s k xs ∧ Contains p xs

def Justifies (s : Summaries) (p : Available) := ∀ k, p k → Provides s p k

def Possible (s : Summaries) (k : Edge) := ∃ p, Justifies s p ∧ p k

theorem applies_iff {rs : Rows} (hit : rs[i]? = some (k,vs)) : Applies rs p i ↔ Contains p vs := by
  unfold Applies Needs
  simp only [hit,Option.some.injEq,Prod.mk.injEq,and_assoc,exists_eq_left']
  constructor
  · exact fun h x present => h x ⟨_,_,rfl,rfl,present⟩
  · rintro h x ⟨_,_,_,rfl,m⟩
    exact h x m

theorem justified_iff (eq : rs.toList = flatten s) : Justified rs p k ↔ Provides s p k := by
  constructor
  · rintro ⟨i,ok,vs,m⟩
    have read : rs.toList[i]? = some (k,vs) := by simpa using m
    exact ⟨vs,flat_iff.mp (eq ▸ List.mem_of_getElem? read),(applies_iff m).mp ok⟩
  · rintro ⟨vs,rule,all⟩
    have found := eq.symm ▸ flat_iff.mpr rule
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp found
    simp only [Array.getElem?_toList] at hit
    exact ⟨i,(applies_iff hit).mpr all,vs,hit⟩

theorem equivalent (eq : rs.toList = flatten s) : Greatest rs = Possible s := by
  funext k
  simp only [Greatest,Candidate,justified_iff eq,Possible,Justifies]

theorem possible_iff : Possible s k ↔ Provides s (Possible s) k := by
  have eq : (flatten s).toArray.toList = flatten s := by simp
  rw [←equivalent eq,greatest_iff,justified_iff eq]

/-- Each formal is justified independently of how the workers are
    enumerated. Reordering both workers and rules preserves permission. -/
theorem rule_congr (eq : ∀ k xs, RuleOf s k xs ↔ RuleOf t k xs) : Possible s = Possible t := by
  funext k
  simp only [Possible,Justifies,Provides,eq]

noncomputable def slots (p : Available) (rs : Rules) : List Nat := by
  classical
  exact (rs.filter (fun r => decide (Contains p r.2))).map Prod.fst

noncomputable def groups (s : Summaries) (p : Available) : Plan :=
  s.map fun r => (r.1,slots p r.2)

theorem slot_iff : i ∈ slots p xs ↔ ∃ needs, (i,needs) ∈ xs ∧ Contains p needs := by
  classical
  simp [slots,List.mem_map,Prod.exists]

end ViveProofs.Inputs
