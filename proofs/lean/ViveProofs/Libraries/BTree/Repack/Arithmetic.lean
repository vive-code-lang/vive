-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Code
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort

theorem quotient (a : i < UInt64.size) (b : j < UInt64.size) : i.toUInt64 / j.toUInt64 = (i/j).toUInt64 := by
  rw [←UInt64.toNat_inj,UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' a,UInt64.toNat_ofNat_of_lt' b,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a)]

theorem remainder (a : i < UInt64.size) (b : j < UInt64.size) (pos : 0 < j) :
    i.toUInt64 % j.toUInt64 = (i%j).toUInt64 := by
  rw [←UInt64.toNat_inj,UInt64.toNat_mod,UInt64.toNat_ofNat_of_lt' a,UInt64.toNat_ofNat_of_lt' b,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ pos) b)]

theorem divmod (site : q.code[pc]? = some (.step (.divmod u v left right) y z))
    (a : i < UInt64.size) (b : j < UInt64.size) (pos : 0 < j)
    (x : readArg (packed n s) left = .ok i.toUInt64) (h : readArg (packed n s) right = .ok j.toUInt64)
    (next : At p pol q n y m ((s.set u (reg (i/j))).set v (reg (i%j))) P) :
    At p pol q n pc m s P := by
  have nz : j.toUInt64 ≠ 0 := by
    intro zero
    have same := congrArg UInt64.toNat zero
    rw [UInt64.toNat_ofNat_of_lt' b,UInt64.toNat_zero] at same
    omega
  refine At.advance site (ok:=true) ?_ next
  simp [runOp,x,h,nz,quotient a b,remainder a b pos,bind,pure,Except.bind,Except.pure,
    packed_set,-Array.set!_eq_setIfInBounds]

theorem selectLT (site : q.code[pc]? = some (.step (.select .lt dst a b yes no) y z))
    (fits : i < UInt64.size) (other : j < UInt64.size)
    (left : readArg (packed n s) a = .ok i.toUInt64) (right : readArg (packed n s) b = .ok j.toUInt64)
    (first : readArg (packed n s) yes = .ok u.toUInt64) (last : readArg (packed n s) no = .ok v.toUInt64)
    (next : At p pol q n y m (s.set dst (reg (if i < j then u else v))) P) :
    At p pol q n pc m s P := by
  refine At.write site dst _ ?_ next
  by_cases lt : i<j <;> simp [runOp,left,right,first,last,cmp_lt fits other,lt,bind,pure,Except.bind,
    Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem subtract {i j : Nat} (le : j ≤ i) : i.toUInt64 - j.toUInt64 = (i-j).toUInt64 := by
  have eq := add (i-j) j
  rw [Nat.sub_add_cancel le] at eq
  rw [←eq]; simp

end ViveProofs.Libraries.BTree.Repack
