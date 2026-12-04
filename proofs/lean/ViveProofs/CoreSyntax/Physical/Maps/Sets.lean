-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Element
import ViveProofs.CoreSyntax.Types.Expression

/-! Layout sets are nonempty, have distinct named tags and retain
    the written order of their members. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (LayoutSet)
open Header (Name identifier_iff bind_iff)
open Types (Each)

private theorem cons_iff : Distinct (x::xs) ↔ x.1 ∉ xs.map Prod.fst ∧ Distinct xs := List.nodup_cons

private theorem more (ok : Distinct (xs ++ ys)) : Distinct ys := by
  induction xs with
  | nil => exact ok
  | cons _ _ ih => exact ih (cons_iff.mp ok).2

private theorem flip (xs : List Layout) : Distinct xs.reverse ↔ Distinct xs := by
  simp only [Distinct,List.map_reverse]
  exact (List.reverse_perm _).nodup_iff

private theorem collect (words : List String) (ready : Distinct prev) :
    words.foldlM LayoutSet.add prev = .ok out ↔ ∃ xs, Each Element words xs ∧ Distinct out ∧ out = xs.reverse ++ prev := by
  induction words generalizing prev with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],.nil,ready,rfl⟩
    · rintro ⟨_,empty,_,rfl⟩; cases empty; rfl
  | cons token words ih =>
    rw [List.foldlM_cons,bind_iff]
    constructor
    · rintro ⟨_,h,rest⟩
      obtain ⟨x,read,notIn,rfl⟩ := add_iff.mp h
      obtain ⟨xs,tail,distinct,order⟩ := (ih (cons_iff.mpr ⟨notIn,ready⟩)).mp rest
      exact ⟨x::xs,.cons read tail,distinct,by simpa using order⟩
    · rintro ⟨xs,src,unique,eq⟩
      cases src with
      | @cons _ x _ values first rest =>
        have e : out = values.reverse ++ x::prev := by simpa using eq
        have incl := more (e ▸ unique)
        exact ⟨_,add_iff.mpr ⟨x,first,(cons_iff.mp incl).1,rfl⟩,(ih incl).mpr ⟨values,rest,unique,e⟩⟩

private theorem parsed (ws : List String) :
    ws.foldlM LayoutSet.add [] = .ok out ↔ Each Element ws out.reverse ∧ Distinct out.reverse := by
  rw [collect ws (by simp [Distinct])]
  constructor
  · rintro ⟨xs,items,unique,rfl⟩
    exact ⟨by simpa using items,(flip _).mpr unique⟩
  · rintro ⟨src,tags⟩
    exact ⟨_,src,(flip _).mp tags,by simp⟩

def DeclaredSet (ws : List String) (s : LayoutSet) :=
  ∃ words, ws = "layouts"::s.name::words ∧ Name s.name ∧ words ≠ [] ∧
    Each Element words s.layouts ∧ Distinct s.layouts

theorem set_iff : LayoutSet.parse ws = .ok s ↔ DeclaredSet ws s := by
  constructor
  · intro ok
    unfold LayoutSet.parse at ok
    split at ok
    · rename_i name entries
      by_cases emp : entries = []
      · simp [emp,bind,Except.bind] at ok
      · simp [emp,bind_iff,identifier_iff,pure,Except.pure] at ok
        obtain ⟨out,read,_,⟨valid,rfl⟩,rfl⟩ := ok
        exact ⟨entries,rfl,valid,emp,(parsed entries).mp read⟩
    · cases ok
  · rintro ⟨text,rfl,id,full,spec,unique⟩
    have d : text.foldlM LayoutSet.add [] = .ok s.layouts.reverse :=
      (parsed text).mpr (by simpa using And.intro spec unique)
    simp [LayoutSet.parse,identifier_iff.mpr ⟨id,rfl⟩,full,d,pure,Except.pure,bind,Except.bind]

def Proper (s : LayoutSet) :=
  Name s.name ∧ s.layouts ≠ [] ∧ Distinct s.layouts ∧ ∀ v ∈ s.layouts, Name v.1

theorem DeclaredSet.proper (read : DeclaredSet ws s) : Proper s := by
  obtain ⟨words,_,id,full,entries,unique⟩ := read
  refine ⟨id,?_,unique,fun _ m => let ⟨_,_,v⟩ := entries.right m; v.2⟩
  intro h
  rw [h] at entries
  cases entries
  contradiction

end ViveProofs.CoreSyntax.Physical.Maps
