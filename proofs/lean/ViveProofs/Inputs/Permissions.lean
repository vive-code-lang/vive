-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Descriptor
import ViveProofs.Inputs.Word
import Vive.Core.Check.Names

/-! The masks computed by the word and descriptor analyses correspond
    to greatest sets of permissions on the checked instructions. The
    word pass validates its result by the ordinary per-formal checker. -/
namespace ViveProofs.Inputs
open Vive.Core
open FormalPlan (solve)

theorem Kind.offers (k : Kind) : Offers (k.rules q) p i ↔ k.accepts q p i := by
  cases k with
  | descriptor => exact Descriptor.offers q
  | word => exact Word.offers q

theorem Kind.source (k : Kind) : RuleOf (k.table g) e vs ↔ ∃ q ∈ g.procs, q.decl.name = e.1 ∧ (e.2,vs) ∈ k.rules q := by
  constructor
  · rintro ⟨_,decl,slot⟩
    obtain ⟨q,m,eq⟩ := List.mem_map.mp decl
    obtain ⟨name,rfl⟩ := Prod.mk.inj eq
    exact ⟨q,m,name,slot⟩
  · rintro ⟨q,m,name,row⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,Prod.ext name rfl⟩,row⟩

theorem Kind.provided (k : Kind) : Provides (k.table g) p j ↔ k.provides g p j := by
  constructor
  · rintro ⟨vs,r,all⟩
    obtain ⟨q,m,eq,slot⟩ := (k.source).mp r
    exact ⟨q,m,eq,k.offers.mp ⟨vs,slot,all⟩⟩
  · rintro ⟨q,m,eq,h⟩
    obtain ⟨vs,r,all⟩ := k.offers.mpr h
    exact ⟨vs,k.source.mpr ⟨q,m,eq,r⟩,all⟩

theorem Kind.solution (k : Kind) : Possible (k.table g) = k.allow g := by
  funext j
  simp only [Possible,Kind.allow,Justifies,Kind.provided,Kind.closed]

theorem Kind.allowed (k : Kind) : k.allow g j ↔ k.provides g (k.allow g) j := by
  rw [←k.solution,possible_iff,k.provided]

theorem descriptor (h : Distinct g) : i ∈ (ByteInputs.index (ByteInputs.build g)).getD n [] ↔
    Kind.descriptor.allow g (n,i) := by
  rw [←Kind.solution]
  exact mask_iff (h.names (k := .descriptor))

theorem Distinct.find (h : Distinct g) : g.findProc? n = some q ↔ q ∈ g.procs ∧ q.decl.name = n := by
  constructor
  · rw [Checked.findProc?_eq]
    intro e
    exact ⟨List.mem_of_find?_eq_some e,eq_of_beq (List.find?_some (p := fun r : CheckedProc => r.decl.name == n) e)⟩
  · rintro ⟨m,rfl⟩
    exact findDecl?_named h m

theorem permits_iff (ins : Instr) (xs) :
    ScalarInputs.permits d xs i ins ↔ Kind.word.permits d (· ∈ xs) i ins := by
  unfold ScalarInputs.permits ScalarInputs.permitsWith
  split
  · rename_i n ts args w yes no
    rw [Kind.permits.eq_1,List.all_eq_true]
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_eq_eq_not,Bool.not_true,true_implies]
    constructor
    · intro h j m
      have x := h (i,j) (List.mk_mem_zipIdx_iff_getElem?.mpr m)
      simpa using x
    · rintro h ⟨a,j⟩ m
      by_cases eq : a = i
      · subst a
        exact .inr (h j (List.mk_mem_zipIdx_iff_getElem?.mp m))
      · exact .inl (by simpa using eq)
  · rw [Kind.permits.eq_3]; assumption
  · rw [Kind.permits.eq_4] <;> first | assumption | simp

private theorem kept {s} (h : Unique s) : j ∈ ScalarInputs.planFormals (solve s) ↔ Possible s j := by
  rw [selected h]
  split
  · rename_i empty_
    have none_ : ¬Possible s j := by
      rintro m
      obtain ⟨_,r,_⟩ := possible_iff.mp m
      have found := flat_iff.mpr r
      rw [List.isEmpty_iff.mp empty_] at found
      cases found
    simp [ScalarInputs.planFormals,none_]
  · rw [possible_iff]
    obtain ⟨n,i⟩ := j
    simp only [ScalarInputs.planFormals,groups,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨_,⟨⟨k,rs⟩,decl,rfl⟩,pos,slot,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨vs,r,all⟩ := slot_iff.mp slot
      exact ⟨vs,⟨_,decl,r⟩,all⟩
    · rintro ⟨vs,⟨rs,decl,r⟩,all⟩
      exact ⟨_,⟨(n,rs),decl,rfl⟩,i,slot_iff.mpr ⟨vs,r,all⟩,rfl⟩

theorem verified (h : Distinct g) : ScalarInputs.buildPlan g = solve (Kind.word.table g) := by
  let plan := solve (Kind.word.table g)
  let xs := ScalarInputs.planFormals plan
  have eq : (· ∈ xs) = Kind.word.allow g := by
    funext j
    rw [←Kind.solution]
    exact propext (kept h.names)
  have ok : xs.all (ScalarInputs.validates g xs) := by
    apply List.all_eq_true.mpr
    intro j m
    have yes : Kind.word.allow g j := by rw [←eq]; exact m
    obtain ⟨q,mem,n,⟨_,_,_,eligible⟩,code⟩ := Kind.word.allowed.mp yes
    have read := h.find.mpr ⟨mem,n⟩
    simp only [ScalarInputs.validates,read,Option.any_some,Bool.and_eq_true,eligible,true_and,←Array.all_toList,List.all_eq_true]
    simpa only [permits_iff,eq] using code
  rw [ScalarInputs.checkedPlan]
  change (if xs.all (ScalarInputs.validates g xs) then plan else []) = plan
  rw [if_pos ok]

theorem word (h : Distinct g) : i ∈ (FormalPlan.index (ScalarInputs.buildPlan g)).getD n [] ↔
    Kind.word.allow g (n,i) := by
  rw [verified h,←Kind.solution]
  exact mask_iff h.names

end ViveProofs.Inputs
