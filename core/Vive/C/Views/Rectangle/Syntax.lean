-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Order
import Vive.C.Views.Affine.Guard

/-! Input and output strides are measured in bytes. A pair of
    views requires the runtime range non-overlap test. -/
namespace Vive.C.Views.Rectangle
open Scalar (Place)

structure Linear where
  x : Nat
  y : Nat
  z : Nat := 0
  deriving DecidableEq, Repr

def Linear.index (v : Linear) (p : Point) := p.row*v.x + p.col*v.y + v.z

structure Port where
  view : Place
  dx : UInt64
  dy : UInt64
  deriving DecidableEq, Repr

def Port.linear (a : Port) : Linear := ⟨a.dx.toNat,a.dy.toNat,0⟩

def Port.test (a : Port) (len rows cols : UInt64) :=
  len ≥ 1 && rows-1 ≤ (len-1)/a.dx && cols-1 ≤ ((len-1) - (rows-1)*a.dx)/a.dy

structure Plan where
  order : Order
  outer : Place
  inner : Place
  rows : Place
  cols : Place
  cap : Option UInt64
  input : Option Port
  output : Option Port
  body : List Affine.Action
  exit : String
  fallback : String
  deriving DecidableEq, Repr

def port (vars : Vars) (s : Slots) (edit : Bool) : Option Port → Option Descriptor
  | none => some ⟨none,0⟩
  | some a => getView vars s a.view edit

def disjoint (src dst : Descriptor) :=
  match src.data,dst.data with
  | some a,some b => a.region ≠ b.region ∨ a.offset + src.len.toNat ≤ b.offset ∨ b.offset + dst.len.toNat ≤ a.offset
  | _,_ => True
instance : Decidable (disjoint src dst) := by unfold disjoint; split <;> infer_instance

def word (v : Place) := (Affine.Key.slot v).get

structure Job where
  rows : UInt64
  cols : UInt64
  src : Descriptor
  dst : Descriptor
  deriving DecidableEq, Repr

def Job.grid (j : Job) := Grid.mk j.rows.toNat j.cols.toNat

def fits (a : Option Port) (d : Descriptor) (j : Job) := a.all fun p => p.test d.len j.rows j.cols

def test (q : Plan) (j : Job) (i : UInt64) :=
  i = 0 ∧ 0 < j.rows ∧ (q.cap.all (fun r => j.rows ≤ r)) ∧ 0 < j.cols ∧ disjoint j.src j.dst ∧
    fits q.input j.src j ∧ fits q.output j.dst j
instance : Decidable (test q j i) := by unfold test; infer_instance

def Plan.open? (q : Plan) (vars : Vars) (s : Slots) : Option (Option Job) := do
  let j := Job.mk (← word q.rows vars s) (← word q.cols vars s) (← port vars s false q.input) (← port vars s true q.output)
  if test q j (← word q.outer vars s) then return some j else return none

end Vive.C.Views.Rectangle
