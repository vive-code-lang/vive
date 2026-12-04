-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Region.Reader
import Vive.Core.Reference.Library.Bytes.Model

/-! A plane has a signed pitch and a logical and readable width.
    The complete readable grid must fit before any row can be
    lent. A mutable row exposes exactly the logical width. -/
namespace Vive.Core.Reference.Library.BytePlane

open ByteRanges
structure Shape where
  origin : UInt64
  pitch : UInt64
  width : UInt64
  readable : UInt64
  rows : UInt64
namespace Shape
def padding (s : Shape) (padded : Bool) := if padded then s else {s with readable:=s.width}
def slot (s : Shape) : Option Value := some (.record [.word s.origin,.word s.pitch,.word s.width,.word s.readable,.word s.rows])
abbrev fits (s : Shape) (view : ByteView) := RowWindows.Fits view.length.toUInt64 s.origin s.readable s.pitch s.rows
abbrev valid (s : Shape) (view : ByteView) := s.width≤s.readable ∧ s.fits view
def physical (s : Shape) (v : ByteView) (y : UInt64) :=
  Collection.Region.atRow v s.origin s.readable s.pitch s.rows y
def row (s : Shape) (v : ByteView) (full : Bool) (y : UInt64) := (s.physical v y).bind fun w =>
  if full then some w else w.window 0 s.width.toNat
def start (s : Shape) (y : UInt64) :=
  if s.readable=0 then 0 else
    if s.pitch.toNat<2^63 then s.origin.toNat+y.toNat*s.pitch.toNat else s.origin.toNat-y.toNat*(-s.pitch).toNat
def size (s : Shape) (full : Bool) := (if full then s.readable else s.width).toNat
def view (s : Shape) (v : ByteView) (full : Bool) (y : UInt64) :=
  {v with start:=v.start+s.start y,length:=s.size full}

variable {s : Shape}
private theorem location (fits : s.fits v) (y : UInt64) (lt : y < s.rows) (pos : s.readable ≠ 0) :
    (s.origin + y * s.pitch).toNat=s.start y := by
  have exact_ := (RowWindows.member_exact pos fits lt).2
  rw [start,if_neg pos]
  by_cases dir : s.pitch.toNat < 2^63
  · rw [if_pos dir] at exact_ ⊢; exact exact_
  · rw [if_neg dir] at exact_ ⊢; omega
theorem valid_at (sized : Bytes.sized v) (y : UInt64) :
    s.physical v y = if y < s.rows ∧ s.fits v then some (s.view v true y) else none := by
  unfold physical Collection.Region.atRow RowWindows.offset?
  by_cases ok : y < s.rows ∧ s.fits v
  · rw [if_pos ok,if_pos ok]
    by_cases zero : s.readable=0
    · simp [zero,ByteView.window,view,size,start]
    have bound := (RowWindows.member_exact zero ok.2 ok.1).1
    rw [UInt64.toNat_ofNat_of_lt' sized,location ok.2 y ok.1 zero] at bound
    have nonzero : s.readable.toNat ≠ 0 := fun e => zero (UInt64.toNat_inj.mp e)
    simp [zero,nonzero,ByteView.window,location ok.2 y ok.1 zero,Nat.not_lt.mpr bound,view,size]
  · rw [if_neg ok,if_neg ok]; rfl
theorem initial (sized : Bytes.sized v) : (s.rows=0 ∨ (s.physical v 0).isSome) ↔ s.fits v := by
  rw [valid_at sized]
  by_cases zero : s.rows=0
  · simp [zero,fits,RowWindows.Fits]
  have positive : 0<s.rows := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun e => zero (UInt64.toNat_inj.mp e)))
  by_cases yes : s.fits v <;> simp [positive,zero,yes]
theorem project (sized : Bytes.sized v) (valid : s.valid v) (full : Bool) (y : UInt64) :
    s.row v full y = if y < s.rows then some (s.view v full y) else none := by
  rw [row,valid_at sized]
  have width : s.width.toNat ≤ s.readable.toNat := UInt64.le_iff_toNat_le.mp valid.1
  by_cases which : y < s.rows
  · rw [if_pos ⟨which,valid.2⟩,if_pos which]
    cases full <;> simp [ByteView.window,view,size, Nat.not_lt.mpr width]
  · simp [which]
end Shape

structure Source where
  view : ByteView
  sized : Bytes.sized view
  shape : Shape
  mem : Memory
  policy : RunPolicy
def Source.args (r : Source) (padded : Bool) (out : Option Value) : Slots :=
  let s := r.shape
  if padded then #[Bytes.view r.view,word s.origin,word s.pitch,word s.width,word s.readable,word s.rows,out]
  else #[Bytes.view r.view,word s.origin,word s.pitch,word s.width,word s.rows,out]
def create (padded : Bool) (r : Source) : Adapter.Call :=
  let s := r.shape.padding padded
  let ok := decide (s.valid r.view)
  ⟨r.args padded none,r.mem,r.policy,0,ok,r.args padded (if ok then s.slot else none),r.mem⟩

structure Request extends Source where y : UInt64
def Request.args (r : Request) (out : Option Value) := #[Bytes.view r.view,r.shape.slot,word r.y,out]
def fetch (full : Bool) (r : Request) : Adapter.Call :=
  let child := r.shape.row r.view full r.y
  ⟨r.args none,r.mem,r.policy,0,child.isSome,r.args (child.map Value.byteView),r.mem⟩

end Vive.Core.Reference.Library.BytePlane
