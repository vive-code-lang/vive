-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Parser

/-! Unsigned subtraction in a reservation comparison follows
ordered bounds on both of its operands. -/
namespace Vive.C.Resources.Transfer

variable {i : Input}

def Valid (i : Input) := i.storage.len ≤ i.storage.capacity ∧ i.storage.capacity < 2^64

theorem Valid.len (ok : Valid i) : i.storage.len.toUInt64.toNat = i.storage.len := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ok.1 ok.2)

theorem Valid.cap (ok : Valid i) : i.storage.capacity.toUInt64.toNat = i.storage.capacity := Nat.mod_eq_of_lt ok.2

theorem subtract {x y : UInt64} (ordered : y.toNat ≤ x.toNat) : (x-y).toNat = x.toNat-y.toNat := by
  have a := UInt64.toNat_lt x
  have b := UInt64.toNat_lt y
  rw [UInt64.toNat_sub]
  omega

theorem admitted (ok : Valid i) (m : Mode) : (expected m).accepts i ↔ accepts m i := by
  have fit := ok.2
  have enough := ok.1
  have b := UInt64.toNat_lt i.stop
  have a := UInt64.toNat_lt i.first
  have d := UInt64.toNat_lt i.dest
  cases m <;> simp [Body.accepts,expected,accepts,Quantity.eval,Input.get,Input.count,
    UInt64.lt_iff_toNat_lt,UInt64.toNat_sub,ok.len,ok.cap] <;> omega

/-- All byte intervals fit in the allocation. The source is inside the
preexisting live prefix, and the extend destination starts at its end. -/
theorem ranges (hit : plan m i w = some out) (performed : out.transfer = some part)
    (ok : Valid i) : part.src+part.bytes ≤ i.storage.len*w ∧ part.dst+part.bytes ≤ out.len*w ∧
      out.len ≤ i.storage.capacity ∧ (part.op = .memcpy → part.src+part.bytes ≤ part.dst) := by
  unfold plan at hit
  split at hit <;> try contradiction
  rename_i used
  cases Option.some.inj hit
  have source : (i.first.toNat+i.count)*w ≤ i.storage.len*w := Nat.mul_le_mul_right _ (by
    obtain ⟨before,inside,_⟩ := used
    unfold Input.count
    omega)
  cases m <;> simp only [action] at performed ⊢ <;> split at performed <;> try contradiction
  · rename_i moved
    cases Option.some.inj performed
    simp only [moved,↓reduceIte,←Nat.add_mul]
    exact ⟨source,Nat.mul_le_mul_right _ used.2.2,ok.1,by simp⟩
  · rename_i moved
    cases Option.some.inj performed
    simp only [moved,↓reduceIte,←Nat.add_mul]
    exact ⟨source,Nat.le_refl _,used.2.2,fun _ => source⟩

end Vive.C.Resources.Transfer
