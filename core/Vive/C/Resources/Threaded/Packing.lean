-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! The link representation on a 64-bit target with eight-byte pointer
alignment. A singleton route uses the pointer directly. Up to eight
routes use its low bits, and larger tables use a second word. -/
namespace Vive.C.Resources.Threaded

private theorem partition {addr ticket mask : BitVec w} (free : addr &&& mask = 0) (small : ticket &&& mask = ticket) :
    (addr ||| ticket) &&& ~~~mask = addr ∧ (addr ||| ticket) &&& mask = ticket := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    have a := congrArg (fun b : BitVec w => b.getLsbD i) free
    have b := congrArg (fun b : BitVec w => b.getLsbD i) small
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_zero] at a b
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not]
    cases h : mask.getLsbD i <;> simp_all

structure Aligned where
  bits : UInt64
  available : bits &&& 7 = 0

def Aligned.zero : Aligned := ⟨0, rfl⟩

private theorem narrow {n : Nat} (bound : n < 8) : n.toUInt64 &&& 7 = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  apply Nat.and_two_pow_sub_one_of_lt_two_pow (n := 3)
  change n % 2^64 < 8
  omega

private theorem splitWord (p : Aligned) (t : UInt64) (f : t &&& 7 = t) :
    (p.bits ||| t) &&& ~~~7 = p.bits ∧ (p.bits ||| t) &&& 7 = t := by
  have low := congrArg UInt64.toBitVec p.available
  have fits := congrArg UInt64.toBitVec f
  obtain ⟨addr,tag⟩ := partition low fits
  exact ⟨UInt64.toBitVec_inj.mp addr,UInt64.toBitVec_inj.mp tag⟩

structure Link where
  word : UInt64
  extra : UInt64
  deriving Repr,DecidableEq,Inhabited

def encode (routes : Nat) (address : UInt64) (ticket : Nat) : Link :=
  if routes ≤ 1 then ⟨address,0⟩
  else if routes ≤ 8 then ⟨address ||| ticket.toUInt64,0⟩
  else ⟨address ||| 0,ticket.toUInt64⟩

def decode (routes : Nat) (key : Link) : UInt64 × Nat :=
  if routes ≤ 1 then (key.word,0)
  else (key.word &&& ~~~7,(if routes ≤ 8 then key.word &&& 7 else key.extra).toNat)

theorem recovered (address : Aligned) (routes ticket : Nat) (small : ticket < routes) (width : routes < 2^64) :
    decode routes (encode routes address.bits ticket) = (address.bits,ticket) := by
  have fit : ticket.toUInt64.toNat = ticket := by
    change ticket % 2^64 = ticket
    exact Nat.mod_eq_of_lt (Nat.lt_trans small width)
  by_cases single : routes ≤ 1
  · have zero : ticket = 0 := by omega
    simp [decode,encode,single,zero]
  by_cases split_ : routes ≤ 8
  · obtain ⟨ptr,code⟩ := splitWord address _ (narrow (Nat.lt_of_lt_of_le small split_))
    simp only [decode,encode,single,split_,↓reduceIte,ptr,code,fit]
  · have ptr := (splitWord address 0 rfl).1
    simp only [decode,encode,single,split_,↓reduceIte,ptr,fit]

end Vive.C.Resources.Threaded
