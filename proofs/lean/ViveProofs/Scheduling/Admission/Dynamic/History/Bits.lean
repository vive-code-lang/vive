-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Script

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

def pack : List Bool → Bits → Bits
  | [],tail => tail
  | bit :: xs,tail => (pack xs tail).push bit

@[simp] theorem pack_len (xs : List Bool) (tail : Bits) : pack xs tail xs.length = tail 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem pack_append (xs ys : List Bool) (tail : Bits) : pack (xs ++ ys) tail = pack xs (pack ys tail) := by
  induction xs with
  | nil => rfl
  | cons bit _ ih => exact congrArg (Bits.push · bit) ih

theorem unfold_pack {bits tail : Bits} : bits = pack (bit::xs) tail ↔ bits 0 = bit ∧ bits.tail = pack xs tail := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨head,rest⟩
    funext i
    cases i with
    | zero => exact head
    | succ i => exact congrFun rest i

/-- An unused suffix with a single set bit distinguishes
    lengths of consumed prefixes, even when all their bits
    have the same value. -/
def marker : Bits := fun n => n == 0

private theorem nonempty {bits : List Bool} (eq : pack bits marker = marker) : bits = [] := by
  have h := congrFun eq bits.length
  rw [pack_len] at h
  simpa [marker] using h.symm

theorem packed {xs ys : List Bool} (eq : pack xs marker = pack ys marker) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (nonempty eq.symm).symm
  | cons bit xs ih =>
    cases ys with
    | nil => exact nonempty eq
    | cons b ys =>
      obtain ⟨rfl,tail⟩ := unfold_pack.mp eq
      exact congrArg (bit :: ·) (ih tail)

end ViveProofs.Scheduling.Admission.Dynamic.History
