-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.State

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

variable {i : Nat} {s : Slots}

def place (s : Slots) (xs : List Nat) (vs : List Value) :=
  (xs.zip vs).foldl (fun s (j,v) => s.set! j (some v)) s

@[simp] theorem width (s : Slots) (xs : List Nat) (vs : List Value) : (place s xs vs).size = s.size := by
  induction xs generalizing s vs with
  | nil => rfl
  | cons x xs ih => cases vs with
    | nil => rfl
    | cons v vs => exact (ih (s.set! x (some v)) vs).trans (by simp)

theorem away (vs : List Value) (ok : i ∉ xs) : (place s xs vs)[i]? = s[i]? := by
  induction xs generalizing s vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at ok
    cases vs with
    | nil => rfl
    | cons v vs => exact (ih (s := s.set! x (some v)) vs ok.2).trans (Array.getElem?_setIfInBounds_ne (Ne.symm ok.1))

theorem placed (n : xs.Nodup) (len : xs.length = vs.length) (fit : ∀ i ∈ xs, i < s.size) :
    Fields (place s xs vs) xs vs := by
  induction xs generalizing s vs with
  | nil => exact ⟨len,by simp⟩
  | cons x xs ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      obtain ⟨apart,rest⟩ := List.nodup_cons.mp n
      obtain ⟨here,range⟩ := List.forall_mem_cons.mp fit
      let t := s.set! x (some v)
      have slots := ih (s := t) rest (Nat.succ.inj len) (by simpa [t] using range)
      refine ⟨len,?_⟩
      rintro (_|k) j hit
      · cases hit
        refine ⟨v,rfl,?_⟩
        change (place t xs vs)[x]? = _
        rw [away vs apart]
        simp [t,here]
      · exact slots.2 k j hit

theorem Fields.read (h : Fields s xs vs) : xs.mapM (liveAt s) = .ok vs := by
  induction xs generalizing vs with
  | nil =>
    have : vs = [] := List.length_eq_zero_iff.mp h.1.symm
    rw [this]; rfl
  | cons x xs ih =>
    cases vs with
    | nil => cases h.1
    | cons v vs =>
      obtain ⟨_,eq,slot⟩ := h.2 0 x rfl
      cases eq
      have src : liveAt s x = .ok v := by simp [liveAt,slot]
      have tail : Fields s xs vs := ⟨Nat.succ.inj h.1,fun k i pos => h.2 (k+1) i pos⟩
      rw [List.mapM_cons,src,ih tail]
      rfl

def close (s : Slots) (xs : List Nat) := xs.foldl (fun s x => s.set! x none) s

theorem missing (h : i ∈ xs ∨ s[i]?.join = none) : (close s xs)[i]?.join = none := by
  induction xs generalizing s with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    apply ih (s := s.set! x none)
    by_cases e : x = i
    · subst x; right
      by_cases hi : i < s.size
      · simp [hi]
      · rw [getElem?_neg (s.set! i none) i (by simpa using hi)]; rfl
    · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne e]
      simpa [Ne.symm e] using h

end Vive.Core.Native.ObjectC.Partition
