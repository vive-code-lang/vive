-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Child

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

theorem testEq (site : q.code[pc]? = some (.step (.cmp .eq a b) y z))
    (a_ : readArg (packed n s) a = .ok i.toUInt64) (b_ : readArg (packed n s) b = .ok j.toUInt64)
    (hi : i < UInt64.size) (hj : j < UInt64.size)
    (pass : i = j → At p pol q n y m s P) (fail : i ≠ j → At p pol q n z m s P) : At p pol q n pc m s P := by
  have same : i.toUInt64 = j.toUInt64 ↔ i = j :=
    ⟨fun h => by simpa [UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hj] using congrArg UInt64.toNat h,
     fun h => by rw [h]⟩
  refine At.branch site (i = j) ?_ pass fail
  by_cases eq : i = j <;> simp [runOp,IR.Cmp.eval,a_,b_,same,eq,bind,Except.bind,pure,Except.pure]

theorem choose (site : q.code[pc]? = some (.step (.select .eq dst a b yes no) y z))
    (left : readArg (packed n s) a = .ok x) (right : readArg (packed n s) b = .ok v)
    (picked : readArg (packed n s) yes = .ok i.toUInt64) (other : readArg (packed n s) no = .ok j.toUInt64)
    (rest : At p pol q n y m (Bank.set s dst (reg (if x = v then i else j))) P) : At p pol q n pc m s P := by
  refine At.write site dst _ ?_ rest
  by_cases eq : x = v <;> simp [runOp,left,right,picked,other,IR.Cmp.eval,eq,bind,pure,Except.bind,Except.pure,
    Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem testLE (site : q.code[pc]? = some (.step (.cmp .le x y) yes no)) (hi : i < UInt64.size) (hj : j < UInt64.size)
    (left : readArg (packed n s) x = .ok i.toUInt64) (right : readArg (packed n s) y = .ok j.toUInt64)
    (pass : i ≤ j → At p pol q n yes m s P) (fail : j < i → At p pol q n no m s P) : At p pol q n pc m s P := by
  refine At.branch site (i ≤ j) ?_ pass (fun h => fail (by omega))
  simp [runOp,left,right,bind,pure,Except.bind,Except.pure,Library.cmp_le hi hj]

theorem restore_three (fst : i ∈ args) (snd : j ∈ args) (thd : k ∈ args)
    (received : (args.map fun t => (packed n (((Bank.set s i a).set j b).set k c))[t]!).toArray = out) :
    restoreArgs (moveArgs (packed n s) args) args out = packed n (((Bank.set s i a).set j b).set k c) :=
  restore_bank received fun t absent => by
    have x : i ≠ t := fun eq => absent (eq ▸ fst)
    have y : j ≠ t := fun eq => absent (eq ▸ snd)
    have z : k ≠ t := fun eq => absent (eq ▸ thd)
    simp [Bank.set,x,y,z]

theorem selectMin (site : q.code[pc]? = some (.step (.select .lt i a b a b) y z))
    (low : left < UInt64.size) (high : right < UInt64.size)
    (one : readArg (packed n s) a = .ok left.toUInt64) (two : readArg (packed n s) b = .ok right.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (min left right))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases smaller : left < right
  · rw [Nat.min_eq_left (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.min_eq_right (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

end ViveProofs.Libraries.Resident
