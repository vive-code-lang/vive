-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame

/-! The sparse retirement pass preserves the frame width and reads
    all parents from the same pre-instruction frame. -/
namespace Vive.Core.Typing

private theorem write_size (f t : Frame) : (writeWindow f ends t j).size = t.size := by
  unfold writeWindow
  split <;> simp

private theorem windows {f : Frame} (ids : List Nat) (base : Frame) (width : base.size = f.size) :
    let after := ids.foldl (writeWindow f ends) base
    after.size = f.size ∧ ∀ i, after[i]? =
      if i ∈ ids ∧ WindowOrigins.active f ends i then some (promote f ends i) else base[i]? := by
  induction ids generalizing base with
  | nil => simp [width]
  | cons j ids ih =>
    obtain ⟨size,at_⟩ := ih (writeWindow f ends base j) ((write_size f base).trans width)
    refine ⟨size,fun i => ?_⟩
    rw [List.foldl_cons,at_]
    by_cases same : i = j
    · subst j
      by_cases on : WindowOrigins.active f ends i
      · have inside : i < base.size := by
          rw [width]
          apply Decidable.byContradiction
          intro outside
          have read := (WindowOrigins.active_iff.mp on).1
          rw [getElem?_neg f i outside] at read
          contradiction
        simp [on,writeWindow,promote,WindowOrigins.update,inside]
      simp [on,writeWindow,WindowOrigins.update]
    have unchanged : (writeWindow f ends base j)[i]? = base[i]? := by
      unfold writeWindow
      split <;> simp [Array.getElem?_setIfInBounds,Ne.symm same]
    simp [same,unchanged]

theorem retired_slots (g : Env) (f : Frame) (op : Op) :
    (retire g f op).size = f.size ∧ ∀ i, (retire g f op)[i]? =
      if i ∈ returnedWindows g ∧ WindowOrigins.active f (endingSlots op) i
      then some (promote f (endingSlots op) i) else f[i]? := by
  unfold retire
  dsimp only
  split
  · rename_i no
    simp [List.isEmpty_iff.mp no,WindowOrigins.active]
  exact windows _ _ rfl

theorem retired_value (g : Env) (f : Frame) (op : Op) (i : Nat) :
    ((retire g f op)[i]?.getD .vacant) =
      if i ∈ returnedWindows g then promote f (endingSlots op) i else f[i]?.getD .vacant := by
  rw [(retired_slots g f op).2]
  by_cases mem : i ∈ returnedWindows g
  · by_cases on : WindowOrigins.active f (endingSlots op) i <;> simp [mem,on,promote,WindowOrigins.update]
  simp [mem]

theorem retire_at (g : Env) (f : Frame) (op : Op) (i : Nat) :
    (retire g f op)[i]? = f[i]? ∨ i ∈ returnedWindows g ∧ (retire g f op)[i]? = some (promote f (endingSlots op) i) := by
  rw [(retired_slots g f op).2]
  split
  · rename_i hit
    exact .inr ⟨hit.1,rfl⟩
  exact .inl rfl

end Vive.Core.Typing
