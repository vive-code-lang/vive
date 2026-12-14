-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Query

/-! The ordinal index tags short spellings with their lengths and mixes
    both halves of each product when folding longer spellings. -/
namespace Vive.Core.Reference.Library.BytePool.Digest
open PackedKey Bytes.Lanes

def factor : UInt64 := 11400714819323198485
def mix (key cell : UInt64) :=
  (key * factor) ^^^ (key.toNat * factor.toNat / 2^64).toUInt64 ^^^ cell
def chunk (r : Query) (i : Nat) := assembled (fun j => r.data (i+j))
def count (r : Query) := (r.len-1)/8
def state (r : Query) : Nat → UInt64
  | 0 => chunk r (r.len-8) ^^^ r.len.toUInt64
  | i+1 => mix (state r i) (chunk r (8*i))
def hash (r : Query) :=
  if r.len<8 then r.packet 0 ||| r.len.toUInt64 else state r (count r)

theorem chunk_read (r : Query) (i : Nat) : UTF8.Prefix.field r i .u64le=chunk r i := by
  apply equal
  intro j lt
  rw [asShift _ lt,chunk,read _ lt]
  have h := CopyBytes.lane_roundtrip r.view r.mem i j .u64le lt
  simpa [ByteLayout.shiftAt,Endian.bits,UTF8.Prefix.field,UTF8.Request.data,Bytes.byte,Nat.add_assoc] using h

theorem same {r s : Query} (h : r.Equal s) : hash r=hash s := by
  unfold hash
  rw [←h.1]
  split
  · rw [h.packet]
  · rename_i large
    have seen (i : Nat) (ok : i+8≤r.len) : chunk r i=chunk s i := by
      apply equal
      intro j lt
      rw [chunk,read _ lt,chunk,read _ lt]
      exact h.2 _ (by omega)
    have fold (i : Nat) (inside : i≤count r) : state r i=state s i := by
      induction i with
      | zero => rw [state,state,←h.1,seen _ (by omega)]
      | succ i ih =>
        rw [state,state,ih (by omega),seen _ (by unfold count at inside;omega)]
    rw [show count s=count r by unfold count;rw [h.1]]
    exact fold _ (Nat.le_refl _)

theorem empty (r : Query) (e : r.len=0) : hash r=0 := by
  have zero : r.packet 0=0 := by
    apply equal
    intro i hi
    rw [Query.packet,raw _ _ hi,e]
    simp [lane,Endian.digit]
  simp [hash,e,zero]

private theorem tag (n i : Nat) (lt : n<8) : lane n.toUInt64 i = if i=0 then n.toUInt8 else 0 := by
  have size := UInt64.toNat_ofNat_of_lt' (show n<2^64 by omega)
  by_cases e : i=0
  · subst i;simp [lane,Endian.digit,Endian.radix,size,Nat.mod_eq_of_lt (show n<256 by omega)]
  · have room : 256≤Endian.radix i := Nat.pow_le_pow_right (by decide : 0<256) (show 1≤i by omega)
    have small : n<Endian.radix i := by omega
    simp [lane,Endian.digit,e,size,Nat.div_eq_of_lt small]

private theorem small (r : Query) (short : r.len<8) {j : Nat} (lt : j<8) :
    lane (hash r) j = if j=0 then r.len.toUInt8 else if 7-j<r.len then r.data (7-j) else 0 := by
  rw [hash,if_pos short,bor,tag _ _ short,Query.packet,raw _ _ lt]
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.min_eq_left (by omega : r.len≤8),UTF8.next,Nat.zero_add]
  by_cases low : j=0
  · simp [low,show ¬7<r.len by omega]
  · simp [low]

/-- Among spellings shorter than eight bytes the tagged packet is injective. -/
theorem short {r s : Query} (a : r.len<8) (b : s.len<8) : hash r=hash s ↔ r.Equal s := by
  refine ⟨?_,same⟩
  intro e
  have tag_ : lane (hash r) 0=lane (hash s) 0 := congrArg (fun x => lane x 0) e
  rw [small r a (by decide),small s b (by decide)] at tag_
  have len : r.len=s.len := by
    have eq := congrArg UInt8.toNat tag_
    simpa [UInt8.toNat_ofNat_of_lt' (show r.len<256 by omega),
      UInt8.toNat_ofNat_of_lt' (show s.len<256 by omega)] using eq
  refine ⟨len,fun i lt => ?_⟩
  have eq : lane (hash r) (7-i)=lane (hash s) (7-i) := congrArg (fun x => lane x (7-i)) e
  rw [small r a (by omega),small s b (by omega)] at eq
  simpa [show 7-i≠0 by omega, show 7-(7-i)=i by omega,←len,lt] using eq

end Vive.Core.Reference.Library.BytePool.Digest
