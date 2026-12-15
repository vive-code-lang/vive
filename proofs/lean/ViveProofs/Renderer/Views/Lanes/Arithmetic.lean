-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Reduction
import ViveProofs.Renderer.Values
import ViveProofs.Renderer.Words.Algebra

/-! The partial XOR fits in a byte. A batch with a narrow sum
    caps the number of lanes before the sum reaches its modulus.
    All promotions and assignment conversions are defined. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views.Lanes C.Scalar

theorem join (op : Method) (a b : UInt64) :
    binary op.op (Words.number a) (Words.number b) = some (Words.number (op.combine a b)) := by
  cases op <;> first | exact Words.add _ _ | exact Words.xor _ _

theorem assoc (op : Method) (x y z : UInt64) :
    op.combine (op.combine x y) z = op.combine x (op.combine y z) := by
  cases op <;> simp [Method.combine,UInt64.add_assoc,UInt64.xor_assoc]

@[simp] theorem neutral (op : Method) (x : UInt64) : op.combine x 0 = x := by cases op <;> simp [Method.combine]
@[simp] theorem start (op : Method) (x : UInt64) : op.combine 0 x = x := by cases op <;> simp [Method.combine]

def Allowance : Method → UInt64 → Nat → Prop
  | .add16,z,n => z.toNat+n < 2^16
  | .add32,z,n => z.toNat+n < 2^32
  | .add64,_,_ => True
  | .xor8,z,_ => ∃ a : UInt8, z = a.toUInt64

abbrev Budget (op : Method) (z : UInt64) (n : Nat) := Allowance op z (n*255)

theorem reserve (ok : op.fits batch) : Budget op 0 (batch.size n) := by
  have bound (t) (h : batch.within t) : (batch.size n)*255 < t := by
    cases batch <;> simp [Batch.within,Batch.size] at * <;> omega
  cases op with
  | xor8 => exact ⟨0,rfl⟩
  | add64 => exact True.intro
  | add16 | add32 => simpa [Budget,Allowance] using bound _ ok

private theorem intFit (z : UInt8) : CType.int.Fits z.toNat := by
  change -(2^31) ≤ (z.toNat : Int) ∧ (z.toNat : Int) ≤ 2^31-1
  have := z.toNat_lt
  omega

private theorem pattern (z : UInt8) : CType.int.pattern z.toNat = z.toNat := by
  change (((z.toNat : Int) % 2^32).toNat) = _
  have := z.toNat_lt
  omega

private theorem bytesFit (z : UInt8) : octet.Fits z.toNat := by
  change 0 ≤ (z.toNat:Int) ∧ (z.toNat:Int) ≤ 255
  have := z.toNat_lt
  omega

private theorem byteXor (a b : UInt8) : Method.xor8.step a.toUInt64 b = some (a ^^^ b).toUInt64 := by
  change some ((octet.convert (CType.int.convert ((CType.int.pattern (CType.int.convert a.toNat) ^^^
    CType.int.pattern (CType.int.convert b.toNat) : Nat) : Int))).toNat.toUInt64) = _
  rw [convert_id (intFit a),convert_id (intFit b),pattern a,pattern b,←UInt8.toNat_xor,convert_id (intFit _),convert_id (bytesFit _)]
  simp

private theorem packedSum (op : Method) (a : UInt64) (b : UInt8) (ok : op.op = .add)
    (t : CType) (promote : op.type.common octet = t) (x : t.Fits a.toNat) (y : t.Fits b.toNat)
    (r : t.Fits ((a.toNat + b.toNat : Nat) : Int)) (s : op.type.Fits ((a.toNat+b.toNat : Nat) : Int)) :
    op.step a b = some (a+b.toUInt64) := by
  have val : binary op.op ⟨op.type,a.toNat⟩ ⟨octet,b.toNat⟩ = some ⟨t,(a.toNat + b.toNat : Nat)⟩ := by
    rw [ok]
    simp only [binary,promote,convert_id x,convert_id y,←Int.natCast_add,Renderer.arithmetic_fit r]
  simp only [Method.step,val,bind,Option.bind,convert_id s]
  change some (a.toNat+b.toNat).toUInt64 = _
  rw [show (a.toNat+b.toNat).toUInt64 = a.toNat.toUInt64+b.toNat.toUInt64 from UInt64.ofNat_add ..]
  simp

private theorem wide (a : UInt64) (b : UInt8) : Method.add64.step a b = some (a+b.toUInt64) := by
  have v : binary Method.add64.op ⟨.u64,a.toNat⟩ ⟨octet,b.toNat⟩ = some (Words.number (a+b.toUInt64)) := Words.add a b.toUInt64
  simp only [Method.step,Method.type,v,bind,Option.bind,Workers.word_cast]
  change some (a+b.toUInt64).toNat.toUInt64 = _
  exact congrArg some UInt64.ofNat_toNat

theorem pay (ok : Allowance op z (n+k)) (x : UInt8) (small : x.toNat ≤ k) :
    op.step z x = some (op.combine z x.toUInt64) ∧ Allowance op (op.combine z x.toUInt64) n := by
  have := x.toNat_lt
  cases op with
  | xor8 =>
    obtain ⟨a,rfl⟩ := ok
    exact ⟨byteXor a x,⟨a ^^^ x,rfl⟩⟩
  | add64 => exact ⟨wide z x,True.intro⟩
  | add16 | add32 =>
    unfold Allowance at ok ⊢
    have bound : z.toNat+x.toNat < 2^64 := by omega
    constructor
    · first
      | apply packedSum .add16 _ _ rfl .int rfl
      | apply packedSum .add32 _ _ rfl (.fixed ⟨false,.u32⟩) rfl
      all_goals simp [Method.type,CType.Fits,CType.lower,CType.upper,CType.bits,CType.signed,Core.IntRep.bits,Core.IR.WordWidth.bits] <;> omega
    · simp [Method.combine,UInt64.toNat_add,Nat.mod_eq_of_lt bound]
      omega

def fold (op : Method) := List.foldr (fun (a : UInt8) tail => op.combine a.toUInt64 tail) 0

theorem limited (ok : Allowance op z (xs.length*k)) (small : ∀ x ∈ xs, x.toNat ≤ k) :
    xs.foldlM op.step z = some (op.combine z (fold op xs)) := by
  induction xs generalizing z with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul] at ok
    obtain ⟨hit,left⟩ := pay ok x (small x (.head _))
    have rest := ih left (fun y mem => small y (.tail x mem))
    simp only [List.foldlM_cons,hit,bind,Option.bind,rest]
    simp [fold,assoc]

theorem subtotal (ok : Budget op z xs.length) : xs.foldlM op.step z = some (op.combine z (fold op xs)) :=
  limited ok (fun x _ => by have := x.toNat_lt; omega)

end ViveProofs.Renderer.Views.Lanes
