-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple

/-! The allocation traversal accumulates operand roles in reverse
    order. Distinct homes let the typed writes be reordered to match
    Reference's declaration-order transfers. -/
namespace Vive.Core.Reference.Typed

variable {resources : Resources}
open Typing
open FrameOccupancy.Composition (layout Fact unpack)

def writeFields (g : Env) (op : Op) (ids : List Nat) (f : Frame) :=
  ids.foldl (fun s i => s.setIfInBounds i (writeState g op i)) f

private theorem write_other (ids : List Nat) (outside : i ∉ ids) :
    (writeFields g op ids f).setIfInBounds i v = writeFields g op ids (f.setIfInBounds i v) := by
  induction ids generalizing f with
  | nil => rfl
  | cons j ids ih =>
    simp only [List.mem_cons, not_or] at outside
    change (writeFields g op ids (f.setIfInBounds j _)).setIfInBounds i v =
      writeFields g op ids ((f.setIfInBounds i v).setIfInBounds j _)
    rw [ih outside.2, Array.setIfInBounds_comm _ _ (Ne.symm outside.1)]

private theorem reverse_writes (ids : List Nat) (v : Nat → SlotState) (f : Frame) :
    ids.foldr (fun i s => s.setIfInBounds i (v i)) f = ids.foldl (fun s i => s.setIfInBounds i (v i)) f := by
  rw [← List.foldl_reverse]
  exact assign_perm (List.reverse_perm ids) v f

theorem pack_writes (which : op = .pack dst ids ∨ ∃ tag, op = .inject dst tag ids) :
    result g f op true =
      (ids.foldl (fun s i => s.setIfInBounds i .vacant) f).setIfInBounds dst (writeState g op dst) := by
  have vacant : takeState g f op = .vacant :=
    takeState_vacant (fun _ _ h => by rcases which with rfl | ⟨_,rfl⟩ <;> contradiction)
  rcases which with rfl | ⟨_,rfl⟩ <;> reduce_writes <;>
    simp [Function.comp_def, List.foldr_map, vacant, reverse_writes]

theorem unpack_writes (which : op = .unpack src ids ∨ ∃ tag, op = .caseOf src tag ids false)
    (apart : src ∉ ids) :
    result g f op true = writeFields g op ids (f.setIfInBounds src (takeState g f op)) := by
  rw [← write_other ids apart]
  rcases which with rfl | ⟨_,rfl⟩ <;> reduce_writes <;>
    simp [Function.comp_def, List.foldr_map, reverse_writes, writeFields]

theorem borrowed_writes (g : Env) (f : Frame) (src tag : Nat) (ids : List Nat) :
    result g f (.caseOf src tag ids true) true = writeFields g (.caseOf src tag ids true) ids f := by
  reduce_writes
  simp [Function.comp_def, List.foldr_map, reverse_writes, writeFields]

theorem Describes.fields (start : Describes g f a) (ids : List Nat) :
    Describes g (writeFields g op ids f) (unpack g.records a ids (ids.map g.ty) basis) := by
  induction ids generalizing f a with
  | nil => exact start
  | cons i rest ih => exact ih (start.write (related_kind _ _))

end Vive.Core.Reference.Typed
