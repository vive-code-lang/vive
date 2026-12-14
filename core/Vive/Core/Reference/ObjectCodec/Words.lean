-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.Operands

/-! Store and decode the scalar members of native objects. -/
namespace Vive.Core.Reference.ObjectCodec

/-- Byte positions are in increasing significance order. -/
@[inline] def lane (v : UInt64) (i : Nat) := (v >>> (8 * i).toUInt64).toUInt8

@[inline] def place (x : UInt8) (i : Nat) := x.toUInt64 <<< (8 * i).toUInt64

@[inline] def word (byte : Nat → UInt8) (n : Nat) :=
  n.fold (fun i _ v => v ||| place (byte i) i) 0

/-- The packed word of a single object scalar. -/
@[inline] def gather (data : ByteArray) (off n : Nat) := word (fun i => data[off+i]!) n

@[inline] def spread (raw : UInt64) (data : ByteArray) (off n : Nat) :=
  CopyBytes.writeBytes data off (lane raw) n

def decode (ty : Ty) (bits : UInt64) : Option Value := do
  match ty with
  | .fp p => return .fp p (BitVec.ofNat p.width bits.toNat)
  | .boolean => guard (bits ≤ 1); return .word bits
  | _ =>
    let d ← ty.intDomain?
    guard (d.contains (d.rep.decode bits))
    return integerValue d (d.rep.canonical bits)

theorem decoded (r : IntRep) (raw : UInt64) : r.lower ≤ r.decode raw ∧ r.decode raw ≤ r.upper := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> simp [IntRep.decode, IntRep.lower, IntRep.upper, IntRep.bits, IR.WordWidth.bits] <;> omega

theorem plain_scalar (plain : (ObjectShape.scalar t).bytePlain) (w : UInt64) :
    (decode t w).isSome := by
  have full (r : IntRep) : (IntDomain.full r).contains ((IntDomain.full r).rep.decode w) := by
    simpa [IntDomain.full,IntDomain.contains] using decoded r w
  cases t <;> simp only [ObjectShape.bytePlain] at plain <;> try contradiction
  case fp => rfl
  case word => simp [decode,Ty.intDomain?,IntDomain.word,full,guard]
  case octet => simp [decode,Ty.intDomain?,IntDomain.octet,full,guard]
  case integer d =>
    have eq : d.storage = IntDomain.full d.storage.rep := beq_iff_eq.mp plain
    simp only [decode,Ty.intDomain?]
    rw [eq]
    simp [full,guard]

end Vive.Core.Reference.ObjectCodec
