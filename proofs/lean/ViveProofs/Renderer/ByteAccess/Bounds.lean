-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Test

/-! Address and value conditions for the direct octet expression
    and braced packed-field operations. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Native (AccessBounds)

def granted (v : Inputs) : AccessBounds → Bool
  | .checked => false
  | .proved => true
  | .preflight flag => v.flags flag

/-- The dispatch or loop facts justify each active omitted check. -/
def BoundsOK (v : Inputs) (bounds : AccessBounds) (l : ByteLayout) :=
  granted v bounds = true → Room v l

theorem checked (v : Inputs) (l : ByteLayout) : BoundsOK v .checked l := by simp [BoundsOK,granted]

def FitsOK (v : Inputs) (fits : Bool) (l : ByteLayout) := fits = true → v.value ≤ l.maxValue

def need : AccessBounds → List Test
  | .checked => [.byteRoom]
  | .proved => []
  | .preflight name => [.either name .byteRoom]

def refusal (t : Test) : AccessBounds → List Test
  | .checked => [t]
  | .proved => []
  | .preflight name => [.unlessFlag name t]

def byte (fits : Bool) : List Test := if fits then [] else [.byteFits]
def size (l : ByteLayout) (fits : Bool) : List Test :=
  if fits || l.bytes == 8 then [] else [.exceeds l.maxValue]

private theorem need_iff (b : AccessBounds) (v : Inputs) :
    (need b).all (Test.eval v) = true ↔ granted v b = true ∨ Room v .u8 := by
  rw [←byte_room]
  cases b <;> simp [need,granted,Test.eval]

private theorem refuse_iff (b : AccessBounds) (v : Inputs) (t : Test) :
    (refusal t b).any (Test.eval v) = false ↔ granted v b = true ∨ t.eval v = false := by
  cases b <;> simp [refusal,granted,Test.eval]
  case preflight flag => cases v.flags flag <;> simp

theorem need_room (ok : BoundsOK v b .u8) :
    (need b).all (Test.eval v) = true ↔ Room v .u8 := by
  rw [need_iff]
  exact ⟨fun h => h.elim ok id,Or.inr⟩

theorem refuse_room (ok : BoundsOK v b l) (same : addresses arg v.pos) (got : short l arg = some t) :
    (refusal t b).any (Test.eval v) = false ↔ Room v l := by
  rw [refuse_iff,short_some same got]
  exact ⟨fun h => h.elim ok id,Or.inr⟩

theorem byte_fits (ok : FitsOK v fits .u8) :
    (byte fits).all (Test.eval v) = true ↔ v.value ≤ ByteLayout.u8.maxValue := by
  cases fits with
  | false => simp [byte,Test.eval,show ByteLayout.u8.maxValue = 255 from rfl]
  | true => simp [byte,ok rfl]

theorem full_width (l : ByteLayout) (full : l.bytes = 8) (word : UInt64) : word ≤ l.maxValue := by
  rw [UInt64.le_iff_toNat_le]
  have limit : l.maxValue.toNat = 2^64-1 := by rw [ByteLayout.maxValue,full]; decide
  have := word.toNat_lt
  omega

theorem size_fits (ok : FitsOK v fits l) :
    (size l fits).any (Test.eval v) = false ↔ v.value ≤ l.maxValue := by
  unfold size
  split
  · rename_i exempt
    rcases Bool.or_eq_true_iff.mp exempt with hit|wide
    · simp [ok hit]
    · simp [full_width l (beq_iff_eq.mp wide)]
  · simp [Test.eval]

end ViveProofs.Renderer.ByteAccess
