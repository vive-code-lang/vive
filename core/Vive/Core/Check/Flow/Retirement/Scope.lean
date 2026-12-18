-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Updates
import Vive.Core.Check.Join.Writes
import Vive.Core.Check.Visible
import Vive.Core.Check.PlaceLoans.Counts

/-! Bounded source frames give bounded, canonical retired frames. -/
namespace Vive.Core.Check.Flow.Retirement
open Typing (Env)
variable {g : Env} {f : Live} {i j : Nat} {op : Op}

private theorem fold (xs : List Nat) (init : Live) (hi : i < init.size) (get : Nat → SlotState) :
    (xs.foldl (fun f j => f.setIfInBounds j (get j)) init)[i]! = if i ∈ xs then get i else init[i]! := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (by simpa using hi),←Array.set!_eq_setIfInBounds,set_cell]
    by_cases same : i = x
    · subst x; simp [hi]
    simp [same,Ne.symm same]

theorem slot (hi : i < f.size) :
    (Typing.retire g f op)[i]! = if i ∈ Typing.returnedWindows g then Typing.promote f (Typing.endingSlots op) i else f[i]! := by
  rw [logical]
  exact fold _ _ hi _

theorem bound (h : MergeableFrame slots f) : WindowOrigins.Bounded f := by
  intro i j hit
  rw [WindowOrigins.parents,cell] at hit
  by_cases valid : i < slots.size
  · rw [h.1]; exact (h.2 i valid).bound j hit
  rw [getElem!_neg f i (by rwa [h.1])] at hit
  contradiction

theorem ready (h : MergeableFrame (Typing.env p d plan).slots f) : Ready (Typing.env p d plan) f op := by
  intro i mem _ j source
  exact h.1 ▸ (bound h).sources source

theorem Ready.effects (h : Ready g b op) (fit : Typing.Fits g a b) (hi : i < g.slots.size) :
    ((Typing.retire g a op)[i]! = a[i]! ∧ (Typing.retire g b op)[i]! = b[i]!) ∨
    Typing.States.Plain g.slots.size (Typing.retire g b op)[i]! := by
  rw [slot (fit.1 ▸ hi),slot (fit.2.1 ▸ hi)]
  split
  · rename_i mem
    cases active : Active b (Typing.endingSlots op) i
    · exact .inl ⟨inactive (inactive_of_fits fit active),inactive active⟩
    exact .inr (h.canonical mem active)
  exact .inl ⟨rfl,rfl⟩

theorem Ready.formed (h : Ready g f op) (legal : MergeableFrame g.slots f) :
    MergeableFrame g.slots (Typing.retire g f op) := by
  refine ⟨?_,fun i hi => ?_⟩
  · exact ((Typing.Fits.refl legal.1).retired op).1
  have old := legal.2 i hi
  rw [slot (legal.1 ▸ hi)]
  split <;> try exact old
  rename_i mem
  cases active : Active f (Typing.endingSlots op) i
  · rwa [inactive active]
  obtain ⟨bare,parents⟩ := Typing.promoted active
  refine ⟨fun j m => h _ mem active _ (parents ▸ m),?_,?_⟩
  · intro can
    have uses := (WindowOrigins.active_iff.mp active).2.1
    simp [WindowOrigins.parents,cell,(old.forget can).2] at uses
  intro p u eq
  rw [eq] at bare
  contradiction

private theorem retained (h : MergeableFrame g.slots f) (hi : i < f.size) (path : WindowOrigins.Reach f ends i j) :
    ∃ v ∈ f.toList, j ∈ v.parents := by
  have any_ (k) (lim : k < f.size) : f[k]! ∈ f.toList := by simp [getElem!_pos f k lim]
  cases path with
  | root hit => exact ⟨_,any_ i hi,by simpa [WindowOrigins.parents,cell] using hit⟩
  | @step k _ _ previous next member =>
    have hk := (bound h).reached previous
    cases Except.ok.inj next
    unfold WindowOrigins.children at member
    split at member <;> try contradiction
    exact ⟨_,any_ k hk,by simpa [WindowOrigins.parents,cell] using member⟩

theorem Ready.held (h : Ready g f op) (legal : MergeableFrame g.slots f) (input : v ∈ (Typing.retire g f op).toList)
    (parent : i ∈ v.parents) : ∃ old ∈ f.toList, i ∈ old.parents := by
  obtain ⟨k,hk,rfl⟩ := Array.mem_iff_getElem.mp (show v ∈ Typing.retire g f op by simpa using input)
  have size := (h.formed legal).1
  have bound_ : k < g.slots.size := size ▸ hk
  have within : k < f.size := legal.1 ▸ bound_
  have held_ : f[k]! ∈ f.toList := by simp [getElem!_pos f k within]
  rw [←getElem!_pos _ k hk,slot within] at parent
  split at parent <;> try exact ⟨_,held_,parent⟩
  rename_i mem
  cases active : Active f (Typing.endingSlots op) k
  · rw [inactive active] at parent
    exact ⟨_,held_,parent⟩
  rw [(Typing.promoted active).2] at parent
  exact retained legal within (WindowOrigins.source_iff.mp parent).1

theorem Ready.separate (h : Ready g f op) (legal : MergeableFrame g.slots f) (ok : Typing.SeparatePlaces g f op) :
    Typing.SeparatePlaces g (Typing.retire g f op) op := by
  rcases ok with partition | flat | fields
  · exact .inl partition
  · exact .inr (.inl flat)
  right; right
  dsimp only [Typing.PlaceAccess]
  intro a mem role
  obtain ⟨operands_,outside⟩ := fields a mem role
  refine ⟨operands_,fun v hv j hj => ?_⟩
  obtain ⟨old,seen,held_⟩ := h.held legal hv hj
  exact outside old seen j held_

theorem Ready.live (_h : Ready g f op) (before : f[i]! = .live) : (Typing.retire g f op)[i]! = .live := by
  have hi : i < f.size := by
    by_cases h : i < f.size
    · exact h
    rw [getElem!_neg f i h] at before
    contradiction
  rw [slot hi]
  split <;> try exact before
  rw [inactive, before]
  simp [Active,WindowOrigins.active,WindowOrigins.parents,cell,before,SlotState.parents]

theorem Ready.free (h : Ready g f op) (legal : MergeableFrame g.slots f) (free : SlotState.hasLoan f j = false) :
    SlotState.hasLoan (Typing.retire g f op) j = false := by
  apply Array.any_eq_false.mpr
  intro i hi kept
  have mem : (Typing.retire g f op)[i] ∈ (Typing.retire g f op).toList := by simp
  obtain ⟨v,seen,holds⟩ := h.held legal mem ((PlaceLoans.retained _).mp kept)
  obtain ⟨k,hk,found⟩ := Array.mem_iff_getElem.mp (show v ∈ f by simpa using seen)
  exact Array.any_eq_false.mp free k hk (found ▸ (PlaceLoans.retained _).mpr holds)

end Vive.Core.Check.Flow.Retirement
