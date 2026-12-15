-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Slots

/-! The selected comparisons use the ABI width, input extent,
    significant digits and checked-shift bounds. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private theorem small (x : Input .zero) : IR.Cmp.le.eval 1 x.val.width = false := by
  have h : x.val.width.toNat = 0 := path x
  simp only [IR.Cmp.eval,UInt64.le_iff_toNat_le,h]; decide
private theorem nonzero (x : Input .large) : IR.Cmp.le.eval 1 x.val.width = true := by
  have h : 8 < x.val.width.toNat := path x
  apply decide_eq_true
  rw [UInt64.le_iff_toNat_le]; change 1 ≤ x.val.width.toNat; omega
private theorem large (x : Input .large) : IR.Cmp.le.eval x.val.width 8 = false := by
  apply decide_eq_false; rw [UInt64.le_iff_toNat_le]; exact Nat.not_le.mpr (path x)
private theorem below (x : Input (.short w)) : IR.Cmp.lt.eval x.val.view.length.toUInt64 (size w).toUInt64 = true := by
  obtain ⟨eq,no⟩ := path x
  rw [eq]; apply decide_eq_true
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' x.val.sized,UInt64.toNat_ofNat_of_lt' (show x.val.n < 2^64 from x.val.width.toNat_lt)]
  exact Nat.lt_of_not_ge no
private theorem enough (x : Input (.run w b)) : IR.Cmp.lt.eval x.val.view.length.toUInt64 (size w).toUInt64 = false := by
  rw [←run_width x]; apply decide_eq_false
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' x.val.sized,UInt64.toNat_ofNat_of_lt' (show x.val.n < 2^64 from x.val.width.toNat_lt)]
  exact Nat.not_lt.mpr (path x).2.1
private theorem fitsField (x : Input (.run w b)) : IR.Cmp.eq.eval (remaining x.val.value (size w)) 0 = works w b := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,zero,←run_width x]
  exact works_ x

private theorem bound (v : UInt8) (h : (255:UInt64) ≤ k) : IR.Cmp.le.eval v.toUInt64 k = true := by
  apply decide_eq_true
  rw [UInt64.le_iff_toNat_le,UInt8.toNat_toUInt64]
  exact Nat.le_trans (Nat.le_of_lt_succ v.toNat_lt) (UInt64.le_iff_toNat_le.mp h)

def compare (s : Format) (t : Route) (op : IR.Cmp) (a b : Key) : Option (Comparison (env s t) op a b) :=
  match s,t,op,a,b with
  | _,.zero,.le,.lit k,.ref .input => if h : k=1 then some ⟨false,fun x => by subst k; exact small x⟩ else none
  | _,.large,.le,.lit k,.ref .input => if h : k=1 then some ⟨true,fun x => by subst k; exact nonzero x⟩ else none
  | _,.large,.le,.ref .input,.lit k => if h : k=8 then some ⟨false,fun x => by subst k; exact large x⟩ else none
  | _,.short w,.lt,.ref .len,.lit k => if h : k=(size w).toUInt64 then some ⟨true,fun x => by subst k; exact below x⟩ else none
  | _,.run w _,.lt,.ref .len,.lit k => if h : k=(size w).toUInt64 then some ⟨false,fun x => by subst k; exact enough x⟩ else none
  | _,.run w r,.eq,.ref (.rem i),.lit k =>
    if h : k=0 ∧ i=size w then some ⟨works w r,fun x => by obtain ⟨rfl,rfl⟩ := h; exact fitsField x⟩ else none
  | _,_,.le,.ref (.digit i),.lit k =>
    if h : 255≤k then some ⟨true,fun x => bound (byte x.val.value i) h⟩ else none
  | _,_,.le,.ref (.octet i),.lit k =>
    if h : 255≤k then some ⟨true,fun x => bound (x.val.data i) h⟩ else none
  | .big,_,.le,.ref (.acc i),.lit k =>
    if h : k=maxWord >>> 8 ∧ i<8 then
      some ⟨true,fun x => by obtain ⟨rfl,lt⟩ := h; exact decide_eq_true (big_ok x.val.data lt)⟩ else none
  | _,_,_,_,_ => none

end Vive.Core.Reference.Library.Endian
