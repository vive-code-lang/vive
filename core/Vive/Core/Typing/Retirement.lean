-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame
import Vive.Core.Loans.RebasePaths

/-! The sparse retirement pass preserves the frame width and reads
    all parents from the same pre-instruction frame. -/
namespace Vive.Core.Typing

theorem retired_slots (g : Env) (f : Frame) (op : Op) :
    (retire g f op).size = f.size ∧ ∀ i, (retire g f op)[i]? =
      if i ∈ returnedWindows g ∧ WindowOrigins.active f (endingSlots op) i
      then some (promote f (endingSlots op) i) else f[i]? := by
  refine ⟨WindowOrigins.image_size _,fun i => ?_⟩
  simp only [retire,WindowOrigins.sweep_at]
  split <;> try rfl
  rename_i on
  simp [promote,WindowOrigins.update,on.2]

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
