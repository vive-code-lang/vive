-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Bounds

/-! The linked transfer uses its exact mathematical byte offsets,
length and intrinsic. Outside the declared interval it refuses
before writing, even for a zero-byte operation. -/
namespace Vive.C.Resources.Transfer

variable {i : Input} {w : UInt64}

private theorem product (fit : i.storage.capacity*w.toNat < 2^64) (range_ : x.toNat ≤ i.storage.capacity) :
    (x*w).toNat = x.toNat*w.toNat := by
  rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ range_) fit)]

theorem executes (ok : Valid i) (fit : i.storage.capacity*w.toNat < 2^64) (m : Mode) :
    (expected m).execute i w = plan m i w.toNat := by
  unfold plan Body.execute
  by_cases use_ : accepts m i
  case neg =>
    have bad : (expected m).accepts i = false := Bool.eq_false_iff.mpr (mt (admitted ok m).mp use_)
    simp [use_,bad,guard]
  have good := (admitted ok m).mpr use_
  simp only [good,guard,if_pos use_,↓reduceIte,Option.bind_eq_bind,Option.bind]
  have lt := use_.1
  have top := use_.2.1
  have enough := ok.1
  have size := ok.2
  have dist : (i.stop-i.first).toNat = i.count := subtract lt
  have bound : i.count ≤ i.storage.capacity := by unfold Input.count; omega
  have first := product (x := i.first) fit (by omega)
  have bytes := (product (x := i.stop-i.first) fit (dist.symm ▸ bound)).trans (congrArg (·*w.toNat) dist)
  cases m
  · have dst : i.dest.toNat+i.count ≤ i.storage.len := use_.2.2
    have dest := product (x := i.dest) fit (by omega)
    simp only [expected,action,Input.get,Quantity.eval,first,bytes,dest,ok.len]
    by_cases empty : i.first = i.stop <;> by_cases self_ : i.first = i.dest <;> simp [empty,self_]
  · have dst : i.storage.len+i.count ≤ i.storage.capacity := use_.2.2
    have dest := product (x := i.storage.len.toUInt64) fit (ok.len.symm ▸ enough)
    have len : (i.storage.len.toUInt64+(i.stop-i.first)).toNat = i.storage.len+i.count := by
      rw [UInt64.toNat_add,ok.len,dist,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt dst size)]
    have zero : i.stop-i.first = 0 ↔ i.count = 0 := by rw [←dist]; exact UInt64.toNat_inj.symm
    simp only [expected,action,Input.get,Quantity.eval,first,bytes,dest,len,ok.len]
    by_cases empty : i.count = 0 <;> simp [zero,empty]

def run (header : String) (mode : Mode) (input : Input) (stride : UInt64) :=
  (parse header mode).map (·.execute input stride)

theorem linked (read : checked header) (ok : Valid i) (fit : i.storage.capacity*w.toNat < 2^64) :
    run header m i w = some (plan m i w.toNat) := by simp [run,parsed read,executes ok fit]

end Vive.C.Resources.Transfer
