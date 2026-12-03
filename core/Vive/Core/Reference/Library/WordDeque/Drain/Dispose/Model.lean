-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Read.Reader
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Reader

/-! To discard a drain, take all unread words, close the gap and
    dispose of the survivor ring. Each consumed word decreases
    the budget by one, leaving the same gap-closing cost. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Drain
open Adapter

namespace Dispose
open Read (classify Input live done)

inductive State where | original | next | ring
  deriving DecidableEq
abbrev Part := Payload Unit State
abbrev Frame := Structured Unit State
abbrev Slot := Symbol Unit Part
def obj (s : State) : Slot := .object (.atom s)
def zero : Slot := .word (.lit 0)
def item : Slot := .word (.ref ())
def raw : Frame := #[obj .original,.vacant]
def step (b : Bool) : Frame := if b then #[obj .next,item] else raw
def returned (b : Bool) : Frame := if b then raw else #[.vacant,obj .ring]
def receive : Frame := #[obj .original]
def acquire (s : State) : Frame := #[obj s,.vacant,.vacant]

def values (whole : Bool) (x : Input b) : Env Unit State where
  scalar _ := x.val.d.wordAt .front
  object
    | .original => x.val.d.owner
    | .next => (x.val.d.next .front).owner
    | .ring => x.val.d.finish.owner
  policy := x.val.policy
  memory i := if i=0 then x.val.mem else releaseMem x.val
  units := if whole then releaseCost x.val.d else x.val.d.cost
abbrev env (whole b : Bool) := World.structured (values whole (b := b))
def choose (r : Context) : Input (classify r) := ⟨r,rfl⟩

theorem reduced (d : Cursor) (h : d.Valid) (active : d.active) :
    releaseCost (d.next .front)+1 = releaseCost d := by
  have n := h.decreased .front active
  let a := if d.width=0 then 0 else min d.selected.first d.excess
  change (d.next .front).left+a+1=d.left+a; omega

theorem closes (d : Cursor) (h : ¬d.active) : d.cost ≤ releaseCost d := by
  simp only [Cursor.cost,releaseCost,h,false_or]; omega

def out (keep : Bool) (r : Context) : Slots := if keep then #[none,some r.d.finish.owner] else #[none]
def finalMem (keep : Bool) (r : Context) := if keep then r.mem else releaseMem r

def closeAll (r : Context) : Call :=
  ⟨Close.params r.d,r.mem,r.policy,releaseCost r.d,true,out true r,r.mem⟩

def scheme (keep : Bool) : Flow.Scheme Input Unit Part where
  world := env false
  site _ := ⟨0,acquire .original,0⟩
  result _ x := ⟨true,out keep x.val,finalMem keep x.val⟩
  potential _ x := releaseCost x.val.d+1
  target b := if b then .more ⟨0,acquire .next,0⟩ else if keep then .done ⟨true,returned false,0⟩ else .done ⟨true,#[.vacant],1⟩

theorem sound (keep : Bool) : (scheme keep).sound := by
  intro b x
  cases b
  · cases keep <;> exact ⟨rfl,Nat.succ_le_succ (closes x.val.d (done x))⟩
  · refine ⟨⟨_,choose (x.val.advance .front)⟩,rfl,rfl,rfl,?_⟩
    change x.val.d.cost+1+(releaseCost (x.val.d.next .front)+1) ≤ releaseCost x.val.d+1
    have z : x.val.d.cost = 0 := if_pos (Or.inl (live x))
    have n := reduced _ x.val.valid (live x)
    omega

theorem close (x : Input b) :
    (env false b x).slots (returned b) = Close.result x.val ∧ decide (¬x.val.d.active) = !b := by
  cases b
  · simp [Close.result,done x]; rfl
  · simp [Close.result,live x]; rfl

theorem get (x : Input b) :
    (env false b x).slots (step b) = (advanceRaw .front x.val).out ∧ (advanceRaw .front x.val).ok=b := by
  unfold advanceRaw
  cases b
  · obtain ⟨_,eq,same⟩ := x.val.valid.exhausted (done x) .front
    simp [eq,same]; rfl
  · simp [x.val.valid.read (live x)]; rfl

end Dispose

end Drain

end Vive.Core.Reference.Library.WordDeque
