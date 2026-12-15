-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Value

namespace Vive.C.Storage
namespace Word
open Scalar (Number CType)

def shape : Layout := ⟨8,8,.number .u64⟩
abbrev number (x : UInt64) : Number := ⟨.u64,x.toNat⟩

theorem shape_eq (ts : Types) : ts.layout .u64 = some shape := by rfl

theorem size (ts : Types) : ts.size .u64 = some 8 := by rfl

theorem fits (x : UInt64) : (x.toNat : Int) % (2^64) = x.toNat := by
  have bound := x.toNat_lt
  omega

theorem converted (x : UInt64) : Scalar.converted .u64 x.toNat = number x := by
  change Number.mk .u64 ((x.toNat : Int) % (2^64)) = _
  rw [fits]

theorem pattern (x : UInt64) : CType.u64.pattern x.toNat = x.toNat := by
  change ((x.toNat : Int) % (2^64)).toNat = _
  rw [fits]
  rfl

abbrev representation (x : UInt64) := encodeNumber (number x) 8

theorem length (x : UInt64) : (representation x).size = 8 := by simp [representation,encodeNumber]

theorem write (ts : Types) (x : UInt64) : encode ts .u64 (.word x) = some (representation x) := by
  simp [encode,Form.convert,Value.word,shape_eq,shape,converted]

def octet (x : UInt64) (n : Nat) := (x.toNat >>> (8*n)).toUInt8.toNat

private def assemble (x : UInt64) : Nat → Nat → Int
  | 0,_ => 0
  | n+1,i => assemble x n (i+1)*256 + octet x i

private theorem eight (x : UInt64) : assemble x 8 0 = x.toNat := by
  have bound := x.toNat_lt
  simp [assemble,octet,Nat.shiftRight_eq_div_pow]
  omega

theorem number_read (x : UInt64) : decodeNumber .u64 (representation x) = some (number x) := by
  simp only [representation,encodeNumber,pattern,decodeNumber,← Array.foldrM_toList,Array.toList_ofFn,
    List.ofFn_succ,List.ofFn_zero,List.foldrM_cons,List.foldrM_nil,pure_bind,Fin.val_zero,Fin.val_succ,Nat.zero_mul,Nat.zero_add]
  change some (Scalar.converted .u64 (assemble x 8 0)) = _
  rw [eight,converted]

theorem read (ts : Types) (x : UInt64) : decode ts .u64 (representation x) = some (.word x) := by
  simp [decode,shape_eq,shape,guard,length,number_read,Value.word]

end Word

end Vive.C.Storage

