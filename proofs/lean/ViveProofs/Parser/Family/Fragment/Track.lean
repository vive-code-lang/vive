-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Forest

/-! Recover an occurrence in a recursive expansion by its
    output ordinal. Each descent records the invoking row,
    selected definition, child index and rendered child text. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

structure Hop where
  caller : ExpandedRow
  use : Use
  index : Nat
  child : ExpandedRow

inductive Track : List Tree → Nat → Nat → ExpandedRow → List Hop → ExpandedRow → Prop
  | leaf : Track (.leaf r::ts) 0 0 r [] r
  | branch (under_ : Track kids k j child hs r) :
      Track (.branch parent u kids::ts) k 0 parent (⟨parent,u,j,child⟩::hs) r
  | later (after_ : Track ts k j parent hs r) :
      Track (head::ts) ((leaves [head]).length+k) (j+1) parent hs r

theorem leaves_cons : leaves (t::ts) = leaves [t] ++ leaves ts := leaves_append [t] ts

theorem Track.leafAt (h : Track ts k j parent hs r) : (leaves ts)[k]? = some r := by
  induction h with
  | leaf => simp [leaves]
  | branch _ ih =>
    have live := (List.getElem?_eq_some_iff.mp ih).1
    rw [leaves,List.getElem?_append_left live]
    exact ih
  | later _ ih =>
    rw [leaves_cons,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact ih

private theorem findTrack {ts : List Tree} {k : Nat} (hit : (leaves ts)[k]? = some r) :
    ∃ j p hs, Track ts k j p hs r := by
  cases ts with
  | nil => simp [leaves] at hit
  | cons t ts =>
    rw [leaves_cons] at hit
    by_cases inside : k < (leaves [t]).length
    · rw [List.getElem?_append_left inside] at hit
      cases t with
      | leaf row =>
        simp [leaves] at inside
        subst k
        simp [leaves] at hit
        subst row
        exact ⟨_,_,_,.leaf⟩
      | branch top u kids =>
        have item : (leaves kids)[k]? = some r := by simpa [leaves] using hit
        obtain ⟨_,_,_,path⟩ := findTrack item
        exact ⟨_,_,_,.branch path⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      obtain ⟨_,_,_,path⟩ := findTrack hit
      have next := Track.later (head:=t) path
      rw [Nat.add_sub_of_le (by omega)] at next
      exact ⟨_,_,_,next⟩
termination_by sizeOf ts

theorem track_iff {k : Nat} : (leaves ts)[k]? = some r ↔ ∃ j p hs, Track ts k j p hs r :=
  ⟨findTrack,fun ⟨_,_,_,tree⟩ => tree.leafAt⟩

private theorem Track.inside (h : Track ts k j p hs r) : k < (leaves ts).length :=
  (List.getElem?_eq_some_iff.mp h.leafAt).1

theorem Track.unique (a : Track ts i j p hs r) (b : Track ts k l q ks s) (eq : i = k) :
    j = l ∧ p = q ∧ hs = ks ∧ r = s := by
  induction a generalizing k l q ks s with
  | leaf =>
    cases b with
    | leaf => exact ⟨rfl,rfl,rfl,rfl⟩
    | later rest => simp [leaves] at eq <;> omega
  | branch sub ih =>
    cases b with
    | branch other =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih other eq
      exact ⟨rfl,rfl,rfl,rfl⟩
    | later rest =>
      have := sub.inside
      simp [leaves] at eq
      omega
  | later rest ih =>
    cases b with
    | leaf => simp [leaves] at eq <;> omega
    | branch sub =>
      have := sub.inside
      simp [leaves] at eq
      omega
    | later more =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih more (by omega)
      exact ⟨rfl,rfl,rfl,rfl⟩

end Fragment

end ViveProofs.Parser.Family
