-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Symbols
import ViveProofs.Renderer.Views.Copy.Backing

/-! The guard checks the two successive extents in unsigned
    arithmetic. Their sum then fits for each point. The row cap
    spaces writable columns so their destinations are injective. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
variable {q : Plan} {j : Job} {m : Heap} {x y : Point} {a : Port}

theorem cover (yes : a.test n j.rows j.cols) (live : j.grid.bounds x) : a.linear.index x < n.toNat := by
  simp only [Port.test,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨one,w⟩,h⟩ := yes
  change x.row < j.rows.toNat ∧ x.col < j.cols.toNat at live
  have rows : (1 : UInt64) ≤ j.rows := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _;omega)
  have cols : (1 : UInt64) ≤ j.cols := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _;omega)
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_div,UInt64.toNat_sub_of_le _ _ one,UInt64.toNat_sub_of_le _ _ rows,
    UInt64.toNat_sub_of_le _ _ cols,UInt64.toNat_one] at w h
  let r := (j.rows.toNat-1)*a.dx.toNat
  have first : r ≤ n.toNat-1 := Nat.le_trans (Nat.mul_le_mul_right _ w) (Nat.div_mul_le_self ..)
  have bound := n.toNat_lt
  have len : ((j.rows-1)*a.dx).toNat = r := by
    rw [UInt64.toNat_mul,UInt64.toNat_sub_of_le _ _ rows,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  have enough : (j.rows-1)*a.dx ≤ n-1 :=
    UInt64.le_iff_toNat_le.mpr (by rwa [len,UInt64.toNat_sub_of_le _ _ one,UInt64.toNat_one])
  rw [UInt64.toNat_sub_of_le _ _ enough,len,UInt64.toNat_sub_of_le _ _ one,UInt64.toNat_one] at h
  have rest : (j.cols.toNat-1)*a.dy.toNat ≤ n.toNat-1-r := Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self ..)
  have here : x.row*a.dx.toNat ≤ r := Nat.mul_le_mul_right _ (by omega)
  have col_ := Nat.mul_le_mul_right a.dy.toNat (show x.col ≤ j.cols.toNat-1 by omega)
  have low : 1 ≤ n.toNat := UInt64.le_iff_toNat_le.mp one
  simp only [Linear.index,Port.linear]
  omega

private theorem columns (a b : Point) (stride : Nat) (h : a.row < stride) (lt : a.col < b.col) :
    a.row + a.col*stride < b.row + b.col*stride := by
  have q := Nat.mul_le_mul_right stride lt
  rw [Nat.succ_mul] at q
  omega

theorem unique (code : controlled q) (test_ : C.Views.Rectangle.test q j i) (out : q.output=some a)
    (h : j.grid.bounds x) (k : j.grid.bounds y) (eq : a.linear.index x = a.linear.index y) : x=y := by
  obtain ⟨unit,cap⟩ := code a (by simp [out])
  have c := test_.2.2.1
  cases e : q.cap <;> simp [e,UInt64.le_iff_toNat_le] at c cap
  simp only [Port.linear,Linear.index,unit,UInt64.toNat_one,Nat.mul_one,Nat.add_zero] at eq
  have a_ : x.row < a.dy.toNat := Nat.lt_of_lt_of_le h.1 (Nat.le_trans c cap)
  have b_ : y.row < a.dy.toNat := Nat.lt_of_lt_of_le k.1 (Nat.le_trans c cap)
  have col_ : x.col = y.col := by
    rcases Nat.lt_trichotomy x.col y.col with lt|same|gt
    · exact (Nat.ne_of_lt (columns _ _ _ a_ lt) eq).elim
    · exact same
    · exact (Nat.ne_of_lt (columns _ _ _ b_ gt) eq.symm).elim
  rw [col_] at eq
  have row_ : x.row=y.row := by omega
  cases x;cases y
  cases col_;cases row_;rfl

def index (v : Option Port) (x : Point) := v.elim 0 (fun p => p.linear.index x)
def loc (d : Descriptor) (v : Option Port) (x : Point) := (d.data.getD ⟨0,0⟩).plus (index v x)

def Valid (v : Option Port) (d : Descriptor) (g : Grid) (m : Heap) :=
  ∀ a, v=some a → ∀ x, g.bounds x →
    a.linear.index x < d.len.toNat ∧ d.at? (a.linear.index x).toUInt64 = some (loc d v x) ∧ (loc d v x).live m

theorem supplied (yes : fits v d j) (src : v.isSome → ByteCopy.Lives d m d.len) : Valid v d j.grid m := by
  intro a eq x live
  subst v
  have small := cover yes live
  have bound : d.len.toNat < UInt64.size := d.len.toNat_lt
  have cnt : (a.linear.index x).toUInt64.toNat = a.linear.index x := UInt64.toNat_ofNat_of_lt' (by omega)
  obtain ⟨ptr,at_,ok⟩ := src rfl (a.linear.index x).toUInt64 (by rwa [cnt])
  have r : ptr=loc d (some a) x := by
    unfold Descriptor.at? at at_
    cases h : d.data <;> simp [h,cnt] at at_
    simp [loc,index,←at_,h]
  cases r
  exact ⟨small,at_,ok⟩

theorem locations (code : controlled q) (test_ : C.Views.Rectangle.test q j i) (out : q.output.isSome)
    (u : j.grid.bounds x) (v : j.grid.bounds y)
    (same : loc j.dst q.output x = loc j.dst q.output y) : x=y := by
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp out
  apply unique code test_ h u v
  simpa [loc,Location.plus,index,h] using congrArg Location.offset same

theorem apart (gap : C.Views.Rectangle.disjoint j.src j.dst) (read : Valid q.input j.src j.grid m)
    (write : Valid q.output j.dst j.grid m) (src : q.input=some a) (out : q.output=some b)
    (u : j.grid.bounds x) (v : j.grid.bounds y) : loc j.src q.input x ≠ loc j.dst q.output y := by
  obtain ⟨l,ptr,_⟩ := read _ src _ u
  obtain ⟨r,ptr',_⟩ := write _ out _ v
  cases h : j.src.data <;> simp [Descriptor.at?,h] at ptr
  cases k : j.dst.data <;> simp [Descriptor.at?,k] at ptr'
  simp only [C.Views.Rectangle.disjoint,h,k] at gap
  intro eq
  have addr := congrArg Location.region eq
  have pos := congrArg Location.offset eq
  simp only [loc,index,Location.plus,h,k,src,out,Option.getD_some,Option.elim_some] at addr pos
  omega

end ViveProofs.Renderer.Views.Rectangle
