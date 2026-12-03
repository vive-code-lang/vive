-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Contract
import ViveProofs.Inference.Package.Implementation.Labels

/-! A declaration names each input once. If it specifies a
    resident's parent, the physical loan selects the position
    of that label. With the nominal contracts, these conditions
    characterize successful implementation matching. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Vive.Surface.Package
open ViveProofs.Surface.Rewrite (bind_ok)
open Std (HashSet)

abbrev Input := ParamDecl × Nat
def label (p : Input) := p.1.name.text

def Honors (member : Member) (loans : Array ResidentInput) (p : Input) :=
  ∀ parent, p.1.origin = some parent → member.parentName? loans p.2 = some parent.text

theorem input_iff : Member.checkInput f loans path seen p = .ok next ↔
    label p ∉ seen ∧ Honors f loans p ∧ next = seen.insert (label p) := by
  obtain ⟨arg,i⟩ := p
  by_cases contains : seen.contains arg.name.text
  · simp [Member.checkInput,label,HashSet.mem_iff_contains,contains,failAt]
    rintro bad
    cases bad
  cases origin : arg.origin with
  | none => simp [Member.checkInput,label,Honors,HashSet.mem_iff_contains,contains,origin,pure,Except.pure,Bind.bind,Except.bind,eq_comm]
  | some parent =>
    by_cases match_ : f.parentName? loans i = some parent.text
    · simp [Member.checkInput,label,Honors,HashSet.mem_iff_contains,contains,origin,match_,pure,Except.pure,Bind.bind,Except.bind,eq_comm]
    · simp [Member.checkInput,label,Honors,HashSet.mem_iff_contains,contains,origin,match_,failAt]
      rintro bad
      cases bad

private def admissible (f : Member) (loans : Array ResidentInput) (seen : HashSet String) (xs : List Input) :=
  (xs.map label).Nodup ∧ ∀ p ∈ xs, label p ∉ seen ∧ Honors f loans p

private theorem step_iff : admissible f loans seen (p :: xs) ↔
    label p ∉ seen ∧ Honors f loans p ∧ admissible f loans (seen.insert (label p)) xs := by
  simp only [admissible,List.map_cons,List.nodup_cons,List.forall_mem_cons,HashSet.mem_insert,beq_iff_eq,not_or]
  constructor
  · rintro ⟨⟨fresh,distinct⟩,⟨first,link⟩,rest⟩
    refine ⟨first,link,distinct,?_⟩
    intro x m
    exact ⟨⟨fun eq => fresh (List.mem_map.mpr ⟨x,m,eq.symm⟩),(rest x m).1⟩,(rest x m).2⟩
  · rintro ⟨here,link,distinct,rest⟩
    refine ⟨⟨?_,distinct⟩,⟨here,link⟩,fun x m => ⟨(rest x m).1.2,(rest x m).2⟩⟩
    intro m
    obtain ⟨x,found,eq⟩ := List.mem_map.mp m
    exact (rest x found).1.1 eq.symm

private theorem list_iff (xs : List Input) (seen : HashSet String) :
    (∃ names, xs.foldlM (Member.checkInput f loans path) seen = .ok names) ↔ admissible f loans seen xs := by
  induction xs generalizing seen with
  | nil => simp [admissible,pure,Except.pure]
  | cons x xs ih =>
    simp only [List.foldlM_cons,bind_ok,input_iff,step_iff,and_assoc,exists_and_left,exists_eq_left,ih]

def Positions (f : Member) (loans : Array ResidentInput) :=
  (labels f.params).toList.Nodup ∧ ∀ p ∈ f.params.zipIdx, Honors f loans p

theorem positions_iff : (∃ names, f.params.zipIdx.foldlM (Member.checkInput f loans path) {} = .ok names) ↔
    Positions f loans := by
  rw [←Array.foldlM_toList,list_iff]
  have keys : (f.params.zipIdx.toList.map label) = (labels f.params).toList := by
    rw [Array.toList_zipIdx,labels,Array.toList_map]
    change List.map ((fun p : ParamDecl => p.name.text) ∘ Prod.fst) _ = _
    rw [← List.map_map,List.zipIdx_map_fst]
  unfold admissible Positions
  rw [keys]
  simp only [Array.mem_toList]
  simp

structure Matches (member : Member) (shared actual : FunctionType) (loans : Array ResidentInput) : Prop where
  types : SameTypes shared actual
  positions : Positions member loans

theorem implementation_iff : Member.checkImplementation f path shared actual loans = .ok () ↔
    ∃ sig, actual = some sig ∧ Matches f shared sig loans := by
  cases actual with
  | none => simp [Member.checkImplementation,failAt]
  | some sig =>
    simp only [Member.checkImplementation,bind_ok,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨⟨⟩,types,pos⟩
      refine ⟨check_types_iff.mp types,(positions_iff (path := path)).mp ?_⟩
      cases hit : f.params.zipIdx.foldlM (Member.checkInput f loans path) {} <;> rw [hit] at pos
      · contradiction
      · exact ⟨_,rfl⟩
    · intro h
      obtain ⟨_,hit⟩ := (positions_iff (path := path)).mpr h.positions
      exact ⟨(),check_types_iff.mpr h.types,by rw [hit]; rfl⟩

theorem Positions.origin {i : Nat} (h : Positions f loans) (arg : f.params[i]? = some p) (decl : p.origin = some parent) :
    ∃ loan ∈ loans, loan.residentInput = i ∧ ∃ q, f.params[loan.parentInput]? = some q ∧ q.name.text = parent.text := by
  have mem : (p,i) ∈ f.params.zipIdx := by
    rw [←Array.mem_toList,Array.toList_zipIdx,List.mem_zipIdx_iff_getElem?]
    simpa using arg
  have found := h.2 _ mem _ decl
  obtain ⟨loan,pick,source⟩ := Option.bind_eq_some.mp found
  obtain ⟨q,at_,key⟩ := Option.bind_eq_some.mp source
  have valid := Array.find?_some pick
  exact ⟨loan,Array.mem_of_find?_eq_some pick,eq_of_beq valid,q,at_,Option.some.inj key⟩

end ViveProofs.Inference.Package.Implementation
