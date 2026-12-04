-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Choices

/-! The ordered Cartesian product contains exactly the assignments
    selecting one tagged layout per dimension. New parameters are
    first in the lookup and interpolation order. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (LayoutSet)
open Vive.Core.LayoutFamily (Choice)
open Header (Name)
open Types (Each)

def Selects (p : Param) (v : String × Layout) := v.1 = p.1 ∧ v.2 ∈ p.2.layouts

private theorem select (p : Param) (vs : List Choice) : u ∈ append vs p ↔ ∃ v ∈ vs, ∃ x, Selects p x ∧ u = x::v := by
  simp only [append,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨v,m,member,here,rfl⟩
    exact ⟨v,m,(p.1,member),⟨rfl,here⟩,rfl⟩
  · rintro ⟨v,m,⟨name,y⟩,⟨same,yes⟩,rfl⟩
    cases same
    exact ⟨v,m,_,yes,rfl⟩

private theorem vector (ps : List Param) (vs : List Choice) :
    u ∈ ps.foldl append vs ↔ ∃ start ∈ vs, ∃ xs, Each Selects ps xs ∧ u = xs.reverse ++ start := by
  induction ps generalizing vs with
  | nil =>
    constructor
    · intro h; exact ⟨u,h,[],.nil,rfl⟩
    · rintro ⟨_,h,_,zero,rfl⟩; cases zero; exact h
  | cons p more ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨start,mem,vs,which,e⟩
      obtain ⟨s,m,x,sel,rfl⟩ := (select p _).mp mem
      exact ⟨s,m,x::vs,.cons sel which,by simpa using e⟩
    · rintro ⟨seed,mem,_,all,e⟩
      cases all with
      | @cons _ x _ xs first rest =>
        exact ⟨x::seed,(select p _).mpr ⟨seed,mem,x,first,rfl⟩,xs,rest,by simpa using e⟩

theorem grid_iff : u ∈ grid ps ↔ Each Selects ps u.reverse := by
  rw [grid,vector]
  constructor
  · rintro ⟨_,mem,_,e,rfl⟩
    cases List.mem_singleton.mp mem
    simpa using e
  · intro h; exact ⟨[],.head _,u.reverse,h,by simp⟩

def count (ps : List Param) := ps.foldr (fun p n => p.2.layouts.length * n) 1

private theorem expand_length (p : Param) (vs : List Choice) : (append vs p).length = vs.length * p.2.layouts.length := by
  induction vs with
  | nil => simp [append]
  | cons hd t ih =>
    simp only [append,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    rw [← ih]
    exact Nat.add_comm _ _

private theorem multiply (ps : List Param) (vs : List Choice) : (ps.foldl append vs).length = vs.length * count ps := by
  induction ps generalizing vs with
  | nil => simp [count]
  | cons p more ih => simp [ih,expand_length,count,Nat.mul_assoc]

theorem grid_length (ps : List Param) : (grid ps).length = count ps := by simp [grid,multiply]

def Domains (sets : List LayoutSet) := ∀ s ∈ sets, Proper s

def Named (choice : Choice) := ∀ v ∈ choice, Name v.1 ∧ Name v.2.1

theorem Params.named (ps : Params sets bound args params) (ok : Domains sets) (m : choice ∈ grid params) : Named choice := by
  intro v hit
  obtain ⟨p,mem,id,sel⟩ := (grid_iff.mp m).right (List.mem_reverse.mpr hit)
  obtain ⟨param,exists_⟩ := ps.domain mem
  exact ⟨id.symm ▸ param,(ok _ exists_).2.2.2 _ sel⟩

theorem Params.size (ps : Params sets bound args params) (all : Domains sets) : 0 < count params := by
  induction ps with
  | empty => exact Nat.zero_lt_one
  | plain _ _ ih => exact ih
  | add item _ ih =>
    have h := (all _ item.2.2.2.2.2.mem).2.1
    exact Nat.mul_pos (Nat.pos_of_ne_zero (fun e => h (List.length_eq_zero_iff.mp e))) ih

end ViveProofs.CoreSyntax.Physical.Maps
