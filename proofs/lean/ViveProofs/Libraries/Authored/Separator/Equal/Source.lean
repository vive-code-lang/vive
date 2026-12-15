-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Code

/-! A forward loan through the opened prefix coincides
    with the original descriptor at that index. The original
    slice supplies every reverse loan. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

variable {ctx : Context} {b : Bounds} {pos : Nat}
local notation "op" => runOp b.source.policy
local notation "m" => b.source.mem
def clipped (b : Bounds) := b.source.data.array.toSubarray b.source.data.start (b.source.data.start+b.high)
private theorem clip (v : Subarray Value) (h : n≤v.size) :
    let w := v.array.toSubarray v.start (v.start+n)
    w.start=v.start ∧ w.stop=v.start+n ∧ w.size=n ∧ (∀ i<n,w[i]?=v[i]?) := by
  have e : v.start+n≤v.array.size := by cases v; simp [Subarray.size] at *;omega
  let w := v.array.toSubarray v.start (v.start+n)
  have lo : w.start=v.start := by simp [w,Array.toSubarray,e]
  have hi : w.stop=v.start+n := by simp [w,Array.toSubarray,e]
  have size : w.size=n := by rw [Subarray.size,lo,hi];omega
  refine ⟨lo,hi,size,fun i k=>?_⟩
  change w[i]?=v[i]?
  rw [getElem?_pos w i (by omega),getElem?_pos v i (by omega)]
  have a : w.array=v.array := by simp [w,Array.toSubarray,e]
  change some (w.array[w.start+i]'(by rw [lo,a];omega))=some (v.array[v.start+i]'(by omega))
  simp only [lo,a]
private theorem projected : Collection.Store.slice (clipped b)=window b := by
  obtain ⟨a,z,_⟩ := clip b.source.data b.valid.2
  have v : (clipped b).array=b.source.data.array := by simp [clipped,Array.toSubarray];repeat' split <;> try rfl
  unfold Collection.Store.slice window
  rw [v];unfold clipped;rw [a,z]
private theorem width : (clipped b).size=b.high := (clip b.source.data b.valid.2).2.2.1
private theorem cell (i : Nat) (h : i<b.high) : (clipped b)[i]?=b.source.data[i]? :=
  (clip b.source.data b.valid.2).2.2.2 i h
theorem open_ : op (ctx.work b false pos false) m (.openSlice 7 0 (.lit 0) (.reg 10))=
    .ok ⟨true,ctx.work b false pos false (window b),m⟩ := by
  let slots := ctx.work b false pos false
  have src : liveAt slots 0=.ok (Collection.Store.slice b.source.data) := rfl
  have n : readArg slots (.reg 10)=.ok b.high.toUInt64 := rfl
  have z : readArg slots (.lit 0)=.ok 0 := rfl
  change op slots _ _=_
  simp only [runOp,Value.elements,projectWindow,src,n,z,UInt64.toNat_ofNat_of_lt' b.fits.2,Collection.Store.slice,Collection.Store.unpack,bind,Except.bind,pure,Except.pure]
  simp [Span.project,b.valid.2];rfl
private def at_ (b : Bounds) (d : Bool) := if d then b.source.data else clipped b
def side (d : Bool) := if d then 0 else 7
def pre (ctx : Context) (b : Bounds) (d : Bool) (i : Nat) := ctx.work b d i false (root b d)
theorem read (d : Bool) (i : Nat) (fits : i<2^64) :
    op (pre ctx b d i) m (.borrowCell 6 (side d) (.reg 15))=
      Collection.borrowed (pre ctx b d i) m 6 ((at_ b d)[i]?) := by
  let st := pre ctx b d i
  have src : liveAt st (side d)=.ok (Collection.held false (Collection.Store.raw (f:=.slice) (at_ b d))) := by
    cases d
    · change liveAt st 7=.ok (Collection.Store.slice (clipped b));rw [projected];rfl
    · rfl
  have arg : readArg st (.reg 15)=.ok i.toUInt64 := rfl
  change op st _ _=_
  rw [Collection.borrow (k:=.slice) (d:=at_ b d) (share:=false) rfl src arg,UInt64.toNat_ofNat_of_lt' fits]
  rfl
theorem boundary :
    op (pre ctx b false b.high) m (.borrowCell 6 7 (.reg 15))=.ok ⟨false,pre ctx b false b.high,m⟩ := by
  have a := read (b:=b) (ctx:=ctx) false b.high b.fits.2
  have z : (at_ b false)[b.high]?=none := getElem?_neg _ _ (show ¬b.high<(clipped b).size by rw [width];omega)
  rw [z] at a;exact a
theorem item (t : Probe) :
    runOp t.bounds.source.policy (pre ctx t.bounds t.back t.index) t.bounds.source.mem (.borrowCell 6 (side t.back) (.reg 15))=
      .ok ⟨true,ctx.ready t false,t.bounds.source.mem⟩ := by
  have e : t.index<t.bounds.high := t.valid.2
  have v : t.index<t.bounds.source.data.size := Nat.lt_of_lt_of_le e t.bounds.valid.2
  have value : t.bounds.source.data[t.index]?=some t.item := by
    unfold Probe.item Collection.Boundary.Slice.element;rw [getElem?_pos t.bounds.source.data t.index v];rfl
  have hit : (at_ t.bounds t.back)[t.index]?=some t.item := by
    unfold at_;split;exact value;exact (cell _ e).trans value
  rw [read t.back _ (Nat.lt_trans e t.bounds.fits.2),hit]
  rfl
theorem enable (t : Probe) :
    runOp t.bounds.source.policy (ctx.ready t false) t.bounds.source.mem (.set 17 (.lit 1))=
      .ok ⟨true,ctx.ready t true,t.bounds.source.mem⟩ := rfl
theorem check (i : Nat) (h : i≤b.high) :
    op (pre ctx b true i) m (.cmp .lt (.reg 9) (.reg 15))=.ok ⟨decide (b.low<i),pre ctx b true i,m⟩ := by
  rw [←cmp_lt b.fits.1 (Nat.lt_of_le_of_lt h b.fits.2)];rfl
theorem prior (i : Nat) (h : b.low<i) :
    op (pre ctx b true i) m (.bin .sub 15 (.reg 15) (.lit 1))=.ok ⟨true,pre ctx b true (i-1),m⟩ := by
  have eq : i.toUInt64-1=(i-1).toUInt64 := word_sub (a:=i) (b:=1) (by omega)
  unfold pre Context.work val;rw [←eq];rfl
theorem forward (i : Nat) :
    op (pre ctx b false i) m (.bin .add 15 (.reg 15) (.lit 1))=.ok ⟨true,pre ctx b false (i+1),m⟩ := by
  have eq : i.toUInt64+1=(i+1).toUInt64 := by simp
  unfold pre Context.work val;rw [←eq];rfl
end Splitting.Equal

end ViveProofs.Libraries.Authored
