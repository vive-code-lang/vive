-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Cursor

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

private theorem enter (r : Given (.enter sz room)) : IR.Cmp.le.eval r.val.x.count r.val.x.k.size=sz := by
  change decide (_≤_)=_
  simp only [UInt64.le_iff_toNat_le]
  exact (entry r).2.1
private theorem position (c : Cursor) : IR.Cmp.lt.eval c.i.toUInt64 (eval c groups)=decide (c.i<c.x.groups) := by
  have s:=small c;have b:=c.bound
  change decide (_<_)=_
  simp only [count,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show c.i<2^64 by omega),
    UInt64.toNat_ofNat_of_lt' (show c.x.groups<2^64 by omega)]
private theorem step (r : Given .full) : IR.Cmp.le.eval r.val.i.toUInt64 2305843009213693951=true := by
  apply decide_eq_true
  apply UInt64.le_iff_toNat_le.mpr
  have s:=small r.val;have b:=r.val.bound
  rw [UInt64.toNat_ofNat_of_lt' (show r.val.i<2^64 by omega)]
  change r.val.i≤2^61-1;omega

def compare (s : Phase) (op : IR.Cmp) (a b : Number F) : Option (Adapter.Comparison (world s) op a b) :=
  match s,op with
  | .enter sz _,.le =>
    if h : a=.ref n ∧ b=.ref size then some ⟨sz,fun r=>by rw [h.1,h.2];exact enter r⟩ else none
  | .full,.lt =>
    if h : a=.ref i ∧ b=.ref groups then some ⟨true,fun r=>by
      rw [h.1,h.2];exact (position r.val).trans (decide_eq_true (full r).2)⟩ else none
  | .full,.le =>
    if h : a=.ref i ∧ b=.lit 2305843009213693951 then some ⟨true,fun r=>by
      rw [h.1,h.2];exact step r⟩ else none
  | .tail _,.lt =>
    if h : a=.ref i ∧ b=.ref groups then some ⟨false,fun r=>by
      rw [h.1,h.2];exact (position r.val).trans (decide_eq_false (by have:=(last r).2.1;omega))⟩ else none
  | _,_=>none

private theorem fragment (r : Given (.tail k)) : r.val.x.count &&& 7=k.val.toUInt64 := by
  rw [←(last r).2.2]
  simpa [Request.tail,Request.n] using Extent.tailSize _ r.val.x.count.toNat_lt

def calculate (s : Phase) (op : IR.Bin) (a b : Number F) : Option (Calculation (world s) op a b) :=
  match s,op with
  | .tail t,.band =>
    if h : a=.ref n ∧ b=.lit 7 then some ⟨.lit t.val.toUInt64,fun r=>by rw [h.1,h.2];exact fragment r⟩
    else Formula.calculate (fun r : Given (.tail t)=>env r.val) .band a b
  | k,f=>Formula.calculate (fun r : Given k=>env r.val) f a b

end Vive.Core.Reference.Library.PackedKey.Export
