-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Window
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! Interpret the symbolic fields of a cut as the corresponding
    positions in the original slice. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Plan (left right cut rev iter choice)
open Sequence (view)
def Slice.store (s : Slice) : (f : Form) → Store f
  | .slice => s.data
  | f => Store.blank f
def Window.input (w : Window) (back : Bool) (p : Point) (x : UInt64 := 0) : Input where
  store k := w.source.store k.kind
  mem := w.source.mem
  policy := w.source.policy
  scalar
    | "left" => w.low.toUInt64
    | "right" => w.high.toUInt64
    | "cut" => (w.at_ back p.size).toUInt64
    | "reverse" => (flag back).toUInt64
    | "stopped" => (flag p.hit).toUInt64
    | _ => x
variable (w : Window) (back : Bool) (p : Point) (x : UInt64)
namespace Fields
local notation "r" => w.input back p x
@[simp] theorem memory : (r).mem=w.source.mem := rfl
@[simp] theorem policy : (r).policy=w.source.policy := rfl
@[simp] theorem source : value r Plan.source=Store.slice w.source.data := rfl
@[simp] theorem data : view.view r=w.source.data := rfl
@[simp] theorem len : view.len r=w.source.data.size := rfl
@[simp] theorem get (i : Nat) : view.get r i = w.source.data[i]? := rfl
@[simp] theorem iter_ : value r iter=w.token := rfl
@[simp] theorem current : value r Plan.current=w.scan back p := rfl
@[simp] theorem probe : value r Plan.awaiting=w.probe back p := rfl
@[simp] theorem lo : evaluate r left=w.low.toUInt64 := rfl
@[simp] theorem hi : evaluate r right=w.high.toUInt64 := rfl
@[simp] theorem pos : evaluate r cut=(w.at_ back p.size).toUInt64 := rfl
@[simp] theorem reverse : evaluate r rev=(flag back).toUInt64 := rfl
@[simp] theorem answer_ : evaluate r choice=x := rfl
@[simp] theorem ask : index r choice=x.toNat := rfl
@[simp] theorem dir : index r rev=flag back := by cases back <;> rfl
@[simp] theorem stop : index r Plan.stopped=flag p.hit := by
  change (flag p.hit).toUInt64.toNat=flag p.hit
  cases p.hit <;> rfl
variable {w} {back p x}
theorem left_ (v : w.valid) : index r left=w.low :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_trans v.1 v.2) w.source.fits)
theorem right_ (v : w.valid) : index r right=w.high :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt v.2 w.source.fits)
theorem cut_ (v : w.valid) (h : p.size≤w.length) : index r cut=w.at_ back p.size := by
  have lt := Nat.lt_of_le_of_lt v.2 w.source.fits
  have posLt : w.at_ back p.size < 2^64 := by
    unfold Window.length at h
    have := v.1
    cases back <;> simp [Window.at_] <;> omega
  exact UInt64.toNat_ofNat_of_lt' posLt
theorem bitsAt (i : Input) (v : Scalar) : value i (bits v)=word (index i v) := by
  simp [word,index]
theorem valueOf (i : Input) (vs : List Scalar) : value i (Plan.vals vs)=Value.record (vs.map (word ∘ index i)) := by
  rw [Plan.vals,Iterator.tuple_value,List.map_map]
  simp only [Function.comp_def,bitsAt]
theorem direction (f : Bool → Tree Outcome) : (Plan.direction f).eval (Question.test r)=(f back).eval (Question.test r) := by
  cases back <;> simp [Plan.direction,Adapter.Diagram.eval,flag]
end Fields
end Boundary

end Vive.Core.Reference.Library.Collection
