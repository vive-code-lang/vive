-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Updates
import Vive.Core.Check.Join.Writes
import Vive.Core.Check.PlaceLoans.Counts

/-! Retirement preserves formation of the slot frame. When two
    compatible frames rebase a window with a single surviving
    parent, they write the same descriptor into that window. -/
namespace Vive.Core.Check.Flow.Retirement
open Typing (Env)
variable {g : Env} {f : Live} {i j : Nat} {op : Op}

theorem Sole.mem (h : Sole xs i) : i ∈ xs := by obtain ⟨_,rfl,_⟩ := h.head; exact .head _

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

theorem Ready.effects (h : Ready g b op) (fit : Typing.Fits g a b) (bound : i < g.slots.size) :
    ((Typing.retire g a op)[i]! = a[i]! ∧ (Typing.retire g b op)[i]! = b[i]!) ∨
    (Typing.retire g a op)[i]! = (Typing.retire g b op)[i]! := by
  rw [slot (fit.1 ▸ bound),slot (fit.2.1 ▸ bound)]
  split
  · exact (h _ (by assumption)).effects fit
  exact .inl ⟨rfl,rfl⟩

theorem Ready.cell (h : Ready g f op) (hi : i < f.size) :
    (Typing.retire g f op)[i]! = f[i]! ∨ ∃ j k, Sole f[i]!.parents j ∧ Sole f[j]!.parents k ∧
      (Typing.retire g f op)[i]! = .borrowed k := by
  rw [slot hi]
  split
  · rcases h i (by assumption) with off | ⟨j,k,end_,_,src,base⟩
    · exact .inl (inactive off)
    exact .inr ⟨j,k,src,base,end_ ▸ rebased src base⟩
  exact .inl rfl

theorem Ready.formed (h : Ready g f op) (legal : MergeableFrame g.slots f) :
    MergeableFrame g.slots (Typing.retire g f op) := by
  refine ⟨?_,fun i hi => ?_⟩
  · exact ((Typing.Fits.refl legal.1).retired op).1
  have original := legal.2 i hi
  rcases h.cell (legal.1 ▸ hi) with same | ⟨j,k,src,base,at_⟩
  · rwa [same]
  rw [at_]
  have parent := legal.2 j (original.bound _ src.mem)
  have bounded := parent.bound k base.mem
  refine ⟨?_,?_,?_⟩
  · intro i hit
    exact (List.mem_singleton.mp hit) ▸ bounded
  · intro light
    exact (src.1 (original.forget light).2).elim
  intro p u eq
  cases eq

theorem Ready.held (h : Ready g f op) (legal : MergeableFrame g.slots f) (input : v ∈ (Typing.retire g f op).toList)
    (parent : i ∈ v.parents) : ∃ old ∈ f.toList, i ∈ old.parents := by
  obtain ⟨k,hk,rfl⟩ := Array.mem_iff_getElem.mp (show v ∈ Typing.retire g f op by simpa using input)
  have size := (h.formed legal).1
  have bound : k < g.slots.size := size ▸ hk
  have within : k < f.size := legal.1 ▸ bound
  have member : ∀ i < f.size, f[i]! ∈ f.toList := by
    intro i hi
    simp [getElem!_pos f i hi]
  rw [←getElem!_pos _ k hk] at parent
  rcases h.cell within with same | ⟨j,x,src,base,eq⟩
  · exact ⟨_,member k within,by rwa [same] at parent⟩
  rw [eq] at parent
  have same : i = x := List.mem_singleton.mp parent
  exact ⟨_,member j (legal.1 ▸ (legal.2 k bound).bound _ src.mem),same ▸ base.mem⟩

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

theorem Ready.live (h : Ready g f op) (before : f[i]! = .live) : (Typing.retire g f op)[i]! = .live := by
  have bound : i < f.size := by
    by_cases hi : i < f.size
    · exact hi
    rw [getElem!_neg f i hi] at before
    contradiction
  rcases h.cell bound with eq | ⟨_,_,src,_⟩
  · exact eq.trans before
  rw [before] at src
  exact (src.1 rfl).elim

theorem Ready.free (h : Ready g f op) (legal : MergeableFrame g.slots f) (free : SlotState.hasLoan f j = false) :
    SlotState.hasLoan (Typing.retire g f op) j = false := by
  apply Array.any_eq_false.mpr
  intro i hi kept
  have mem : (Typing.retire g f op)[i] ∈ (Typing.retire g f op).toList := by simp
  obtain ⟨v,seen,holds⟩ := h.held legal mem ((PlaceLoans.retained _).mp kept)
  obtain ⟨k,hk,found⟩ := Array.mem_iff_getElem.mp (show v ∈ f by simpa using seen)
  exact Array.any_eq_false.mp free k hk (found ▸ (PlaceLoans.retained _).mpr holds)

end Vive.Core.Check.Flow.Retirement
