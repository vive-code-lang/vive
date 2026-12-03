-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Slots

/-! Relate the selected size and free-list tests to the
    allocation plan. A zero free-list head means all slots
    below the high water mark hold residents. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash

open Adapter
theorem free_ (t : Table) (h : t.Valid) : t.links vacant=0 ↔ t.holes=[] := by
  by_cases e : t.holes=[]
  · simp only [Supply.free_nil h e,e]
  have n := Supply.inside h (.inl e)
  have fit : Supply.index t+1<2^64 := Nat.lt_of_le_of_lt n (cap_fit h.fits)
  rw [Supply.free_some h e,encode,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_zero]
  simp [e]

private theorem free (x : Entry s) (keep : s≠.keep) :
    IR.Cmp.eq.eval (x.val.t.links vacant) 0=s.dense := by
  have test : IR.Cmp.eq.eval (x.val.t.links vacant) 0=decide x.val.dense := by
    apply Bool.eq_iff_iff.mpr
    simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,Input.dense,free_ _ x.val.valid]
  exact test.trans ((known x).dense keep)
private theorem equal (x : Entry s) : IR.Cmp.eq.eval x.val.cap.toUInt64 x.val.t.cap.toUInt64=decide (s=.keep) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (cap_fit x.val.fits),
    UInt64.toNat_ofNat_of_lt' (cap_fit x.val.valid.fits),decide_eq_true_eq,(known x).same]
private theorem large (x : Entry s) (h : s≠.keep) : IR.Cmp.lt.eval x.val.t.cap.toUInt64 x.val.cap.toUInt64=true :=
  (cmp_lt (cap_fit x.val.valid.fits) (cap_fit x.val.fits)).trans (decide_eq_true (more x h))
def compareEnter (s : Status) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (startEnv s) op a b) :=
  match op,a,b with
  | .eq,.ref .cap,.ref .oldCap => some ⟨decide (s=.keep),equal⟩
  | .lt,.ref .oldCap,.ref .cap => if h : s≠.keep then some ⟨true,fun x => large x h⟩ else none
  | .eq,.ref .free,.lit n =>
    if h : n=0 ∧ s≠.keep then some ⟨s.dense,fun x => by obtain ⟨rfl,h⟩ := h; exact free x h⟩ else none
  | _,_,_ => none
def calcEnter (s : Status) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (startEnv s) op a b) :=
  match op,a,b with
  | .add,.ref .cap,.ref .cap => some ⟨.ref .dirs,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .add,.ref .dirs,.ref .cap => some ⟨.ref .size,fun _ => (UInt64.ofNat_add ..).symm⟩
  | .sub,.ref .dirs,.lit n => if h : n=1 then some ⟨.ref .mask,fun _ => by subst n; rfl⟩ else none
  | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun x => by
    subst n; change mask x.val.cap+1=(dirs x.val.cap).toUInt64; simp [mask]⟩ else none
  | _,_,_ => none

private theorem loop (x : Point d k) : IR.Cmp.lt.eval x.val.i.toUInt64 x.val.src.t.top.toUInt64=decide (k.pick≠.end_) := by
  have v := x.val.end_
  rw [picked x] at v
  have e : x.val.i<x.val.src.t.top ↔ k.pick≠.end_ := by
    have len := x.val.extent
    rw [Ne,v,←List.length_eq_zero_iff]; omega
  exact (cmp_lt x.val.bound x.val.sized).trans (decide_eq_decide.mpr e)
def compareLoop (k : Kind d) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (scan k) op a b) :=
  match op,a,b with
  | .lt,.ref .i,.ref .top => some ⟨decide (k.pick≠.end_),loop⟩
  | _,_,_ => none

private theorem bucket_ (x : Point d k) :
    IR.Bin.band.eval (hash x.val.key) (mask x.val.src.cap) = (bucket x.val.acc.cap x.val.key).toUInt64 := by
  rw [x.val.same,bucket_word]; rfl
private theorem offset (x : Point d k) : (dirs x.val.src.cap).toUInt64+x.val.acc.top.toUInt64=(dirs x.val.acc.cap+x.val.acc.top).toUInt64 := by
  rw [x.val.same]; exact (UInt64.ofNat_add ..).symm
def calcLoop (k : Kind d) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (scan k) op a b) :=
  match op,a,b with
  | .band,.ref .hash,.ref .mask => some ⟨.ref .head,bucket_⟩
  | .add,.ref .i,.lit n => if h : n=1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
  | .add,.ref .j,.lit n => if h : n=1 then some ⟨.ref .add,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
  | .add,.ref .dirs,.ref .j => some ⟨.ref .addr,offset⟩
  | .add,.ref .dirs,.ref .i =>
    if h : d then some ⟨.ref .addr,fun x => by
      have eq := (x.val.full h).2.1
      change (dirs x.val.src.cap).toUInt64+x.val.i.toUInt64=_
      rw [←eq]; exact offset x⟩ else none
  | _,_,_ => none

end Vive.Core.Reference.Library.WordSet.Rehash
