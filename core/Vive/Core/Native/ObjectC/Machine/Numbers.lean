-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects (Storage)
open C.Objects.Machine (ctype)

def bits (k : Storage) (input : UInt64) := intWord ((ctype k).convert input.toNat)

private theorem recovered (rep : IntRep) (x : Int) (h : rep.lower ≤ x ∧ x ≤ rep.upper) :
    rep.decode (intWord x) = x := by
  have := intWord_nat x
  obtain ⟨s,w⟩ := rep
  cases s <;> cases w <;> simp [IntRep.decode,IntRep.lower,IntRep.upper,IntRep.bits,IR.WordWidth.bits] at h ⊢ <;> omega

private theorem flag (input : UInt64) : bits .flag input = if input.toNat = 0 then 0 else 1 := by
  simp only [bits,ctype,C.Scalar.CType.convert,if_true]
  by_cases eq : input.toNat = 0
  · rw [eq]; rfl
  · rw [if_neg (show (input.toNat : Int) ≠ 0 by omega),if_neg eq]; rfl

theorem normalized (k : Storage) (x : UInt64) : Normal k (bits k x) := by
  change bits k (bits k x) = _
  cases k with
  | flag => simp only [flag]; split <;> rfl
  | integer r =>
    simp only [bits,ctype,interpreted]
    rw [recovered r _ (decoded r x)]

theorem Normal.bits {s : Storage} {raw : UInt64} (h : Normal s raw) : Bits ((ctype s).convert raw.toNat) raw s := by
  cases s with
  | integer => unfold Bits; rw [h]
  | flag =>
    change Machine.bits .flag raw = raw at h
    rw [flag] at h
    split at h <;> cases h
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨by decide,rfl⟩

private theorem fromInteger {d : IntDomain} (ty : t.intDomain? = some d)
    (read : decode t raw = some v) : Carrier v (bits (.integer d.rep) raw) := by
  have decl : decode t raw = if d.contains (d.rep.decode raw)
      then some (integerValue d (intWord (d.rep.decode raw))) else none := by
    cases t <;> try contradiction
    all_goals simp [decode,ty,guard]; split <;> rfl
  rw [decl] at read
  split at read
  · rename_i ok
    cases read
    rw [bits,ctype,interpreted]
    have ⟨lo,hi⟩ := decoded d.rep raw
    exact (ObjectCodec.Scalar.int ty lo hi ok).carrier
  · cases read

private theorem unsigned (w : IR.WordWidth) (raw : UInt64) :
    (raw.toNat % 2^w.bits).toUInt64 = bits (.integer ⟨false,w⟩) raw := by
  apply UInt64.toNat_inj.mp
  rw [bits,ctype,interpreted]
  change (raw.toNat % 2^w.bits) % 2^64 = _
  have := UInt64.toNat_lt raw
  have h := intWord_nat ((IntRep.mk false w).decode raw)
  cases w <;> simp [IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits] at h ⊢ <;> omega

theorem fromScalar {t : Ty} (k : stage (.scalar t) = some st) (read : decode t raw = some val) :
    Carrier val (bits st raw) := by
  cases t <;> try contradiction
  case word => cases k; exact fromInteger (t := .word) rfl read
  case octet => cases k; exact fromInteger (t := .octet) rfl read
  case integer d => cases k; exact fromInteger (t := .integer d) rfl read
  case boolean =>
    cases k
    by_cases h : raw ≤ 1
    · have := UInt64.le_iff_toNat_le.mp h
      change raw.toNat ≤ 1 at this
      simp [decode,h] at read
      cases read
      have same : bits .flag raw = raw := by
        rw [flag]
        split <;> apply UInt64.toNat_inj.mp
        · change 0 = raw.toNat; omega
        · change 1 = raw.toNat; omega
      rw [same]; exact .word
    · simp [decode,guard,h] at read
      cases read
  case fp p =>
    cases read
    suffices (BitVec.ofNat p.width raw.toNat).toNat.toUInt64 = bits st raw by rw [←this]; exact .fp
    rw [BitVec.toNat_ofNat]
    cases p <;> cases k
    · exact unsigned .u32 raw
    · exact unsigned .u64 raw

theorem equalBits (a : Carrier v x) (b : Carrier v y) : x = y := by cases a <;> cases b <;> rfl

theorem fromStored (form : Stored data s off v) : Packed data s off v := by
  apply ObjectCodec.Image.weaken form
  intro t v raw logical_
  refine ⟨logical_.carrier,?_⟩
  intro k stage_
  have leaf := fromScalar stage_ logical_.recovered
  exact (equalBits leaf logical_.carrier) ▸ normalized k _

end Vive.Core.Native.ObjectC.Machine
