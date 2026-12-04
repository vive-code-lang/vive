-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Step

/-! Layout parameters are declared in operand order. Their names
    are distinct and each domain is chosen from the supplied sets. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (LayoutSet)
open Vive.Core.LayoutFamily (Assignments add choices)
open Header (Name bind_iff)

inductive Params (sets : List LayoutSet) : List String → List String → List Param → Prop
  | empty : Params sets seen [] []
  | plain (clean : Plain word) (next : Params sets seen words params) : Params sets seen (word::words) params
  | add (item : Parameter sets seen word p) (next : Params sets (p.1::seen) words params) :
      Params sets seen (word::words) (p::params)

theorem Params.domain (h : Params sets prev words ps) (m : p ∈ ps) : Name p.1 ∧ p.2 ∈ sets := by
  induction h with
  | empty => simp at m
  | plain _ _ ih => exact ih m
  | add item _ ih =>
    rcases List.mem_cons.mp m with rfl | more
    · exact ⟨item.2.2.1,item.2.2.2.2.2.mem⟩
    · exact ih more

theorem Params.spelling (h : Params sets prev words ps) (m : word ∈ words) :
    Plain word ∨ ∃ p ∈ ps, word = joined p.1 p.2.name := by
  induction h with
  | empty => simp at m
  | plain plain _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact .inl plain
    · exact ih tail
  | add first _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact .inr ⟨_,.head _,first.1⟩
    · rcases ih tail with plain | ⟨p,mem,w⟩
      · exact .inl plain
      · exact .inr ⟨p,.tail _ mem,w⟩

theorem Params.distinct (h : Params sets prev words ps) : (ps.map Prod.fst).Nodup ∧ ∀ name ∈ ps.map Prod.fst, name ∉ prev := by
  induction h with
  | empty => simp
  | plain _ _ ih => exact ih
  | @add _ _ p _ _ item _ ih =>
    simp only [List.map_cons,List.nodup_cons,List.forall_mem_cons]
    exact ⟨⟨fun m => ih.2 _ m (.head _),ih.1⟩,item.2.2.2.1,fun n m seen => ih.2 n m (.tail _ seen)⟩

private theorem across (words : List String) : words.foldlM (add sets) s = .ok t ↔
    ∃ ps, Params sets s.bound words ps ∧ t = ps.foldl bindParam s := by
  induction words generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],.empty,rfl⟩
    · rintro ⟨_,none,rfl⟩; cases none; rfl
  | cons word more ih =>
    rw [List.foldlM_cons,bind_iff]
    constructor
    · rintro ⟨next,h,end_⟩
      obtain ⟨ps,tail,t⟩ := ih.mp end_
      rcases step_iff.mp h with ⟨plain,rfl⟩ | ⟨p,arg,rfl⟩
      · exact ⟨ps,.plain plain tail,t⟩
      · exact ⟨p::ps,.add arg tail,t⟩
    · rintro ⟨ps,k,rfl⟩
      cases k with
      | plain head tail => exact ⟨s,step_iff.mpr (.inl ⟨head,rfl⟩),ih.mpr ⟨_,tail,rfl⟩⟩
      | add p tail => exact ⟨_,step_iff.mpr (.inr ⟨_,p,rfl⟩),ih.mpr ⟨_,tail,rfl⟩⟩

def grid (ps : List Param) := ps.foldl append [[]]

private theorem products (ps : List Param) (s : Assignments) : (ps.foldl bindParam s).variants = ps.foldl append s.variants := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (bindParam s p)

theorem choices_iff : choices sets words = .ok vs ↔ ∃ ps, Params sets [] words ps ∧ vs = grid ps := by
  simp only [choices,bind_iff,pure,Except.pure,Except.ok.injEq,across]
  constructor
  · rintro ⟨_,⟨ps,t,rfl⟩,rfl⟩
    exact ⟨ps,t,products ps _⟩
  · rintro ⟨ps,t,rfl⟩
    exact ⟨_,⟨ps,t,rfl⟩,products ps _⟩

end ViveProofs.CoreSyntax.Physical.Maps
