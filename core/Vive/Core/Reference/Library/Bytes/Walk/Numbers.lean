-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Symbols

namespace Vive.Core.Reference.Library.Bytes.Walk.Symbolic
open Adapter

def Mark.limit : Mark → UInt64
  | .param f => f.limit
  | .offset | .key => 63
  | .past | .next => 64
  | .amount => 319

private theorem after_key (d : Point s) : (d.key+1).toUInt64.toNat = d.key+1 :=
  UInt64.toNat_ofNat_of_lt' (by have := d.key_lt; change _ < 2^64; omega)

private theorem bounded (d : Point s) (a : Mark) : (env d).scalar a ≤ a.limit := by
  cases a with
  | param f => exact f.bounded d.req
  | offset => exact Point.small d.offset_lt
  | key => exact Point.small d.key_lt
  | amount => exact UInt64.le_iff_toNat_le.mpr (by change d.amount.toUInt64.toNat ≤ 319; rw [d.amount_repr]; exact d.amount_lt)
  | past | next =>
    have := d.offset_lt
    have := d.key_lt
    apply UInt64.le_iff_toNat_le.mpr
    simp [env,Mark.limit]
    omega

private theorem more (d : Point (some p)) : IR.Cmp.lt.eval d.i.toUInt64 d.req.count.val.toUInt64 = p.more := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,Point.repr d.offset_lt,Point.repr d.req.count.isLt]
  exact d.facts.more.symm

private theorem outside (d : Point (some p)) (entered : p.more) :
    IR.Cmp.le.eval d.req.view.length.toUInt64 d.key.toUInt64 = !p.lends := by
  have h : p.lends ↔ d.key < d.req.view.length := by simpa [entered,Point.key] using d.facts.lends
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,Point.repr d.req.extent,Point.repr d.key_lt]
  simpa using (not_congr h).symm

private theorem endpoint (d : Point (some p)) (loan : p.lends) :
    IR.Cmp.le.eval (d.key+1).toUInt64 d.req.view.length.toUInt64 = true := by
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,Point.repr d.req.extent,after_key]
  exact d.inside loan

private theorem checking (d : Point (some p)) (ok : p.accepts) :
    IR.Cmp.eq.eval d.req.flow.val.toUInt64 2 = p.casts := by
  have eq := d.facts.casts
  simp only [ok,true_and] at eq
  have small : d.req.flow.val < 64 := by have := d.req.flow.isLt; omega
  apply Bool.eq_iff_iff.mpr
  simpa [IR.Cmp.eval,←UInt64.toNat_inj,Point.repr small] using eq.symm

private theorem guard (d : Point (some p)) (cast : p.casts) :
    IR.Cmp.le.eval d.req.guard.val.toUInt64 2 = (p != .trap) := by
  have eq := d.facts.trap
  simp only [cast,true_and] at eq
  have small : d.req.guard.val < 64 := by have := d.req.guard.isLt; omega
  apply Bool.eq_iff_iff.mpr
  simpa [IR.Cmp.eval,UInt64.le_iff_toNat_le,Point.repr small] using (not_congr eq).symm

private def split? (s : Option Path) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (readerEnv s) op a b) := match s,op,a,b with
  | some p,.lt,.ref .offset,.ref (.param .count) => some ⟨p.more,more⟩
  | some p,.le,.ref (.param .length),.ref .key =>
    if h : p.more then some ⟨!p.lends,fun x => outside x h⟩ else none
  | some p,.le,.ref .past,.ref (.param .length) =>
    if h : p.lends then some ⟨true,fun x => endpoint x h⟩ else none
  | some p,.eq,.ref (.param .flow),.lit n =>
    if h : n = 2 ∧ p.accepts then some ⟨p.casts,fun x => by rw [h.1]; exact checking x h.2⟩ else none
  | some p,.le,.ref (.param .guard),.lit n =>
    if h : n = 2 ∧ p.casts then some ⟨p != .trap,fun x => by rw [h.1]; exact guard x h.2⟩ else none
  | _,_,_,_ => none

def compare? (s : Option Path) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (readerEnv s) op a b) := do
  if let some proof := split? s op a b then return proof
  match op,a,b with
  | .le,.ref .key,.ref .past => return ⟨true,fun x => by
      change IR.Cmp.le.eval x.key.toUInt64 (x.key+1).toUInt64 = true
      simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,Point.repr x.key_lt,after_key]; omega⟩
  | .le,.ref a,.lit n =>
    if h : a.limit ≤ n then return ⟨true,fun x => decide_eq_true (UInt64.le_trans (bounded x a) h)⟩
    none
  | _,_,_ => none

def calculate? (s : Option Path) (op : IR.Bin) (a b : Number Mark) :
    Option (Calculation (readerEnv s) op a b) := match op,a,b with
  | .add,.ref (.param .first),.ref .offset =>
    some ⟨.ref .key,fun d => by change d.req.first.val.toUInt64+d.i.toUInt64 = (d.req.first.val+d.i).toUInt64; simp⟩
  | .add,.ref .key,.lit n =>
    if h : n = 1 then some ⟨.ref .past,fun d => by change d.key.toUInt64+n = (d.key+1).toUInt64; simp [h]⟩ else none
  | .add,.ref .offset,.lit n =>
    if h : n = 1 then some ⟨.ref .next,fun d => by change d.i.toUInt64+n = (d.i+1).toUInt64; simp [h]⟩ else none
  | .sub,.ref .past,.ref .key =>
    some ⟨.lit 1,fun d => by change (d.key+1).toUInt64-d.key.toUInt64 = 1; simp [UInt64.add_comm]⟩
  | _,_,_ => none

end Vive.Core.Reference.Library.Bytes.Walk.Symbolic
