-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Read.Reader
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Reader

/-! Each unread resident released from the front decreases the
    budget by one, leaving the same gap-closing cost. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Dispose
open Read (classify Input live done)

inductive State where | original | next | ring | item
  deriving DecidableEq
abbrev Part := Payload Unit State
abbrev Frame := Structured Unit State
abbrev Slot := Symbol Unit Part
def obj (s : State) : Slot := .object (.atom s)
def zero : Slot := .word (.lit 0)
def raw : Frame := #[obj .original,.vacant]
def step (b : Bool) : Frame := if b then #[obj .next,obj .item] else raw
def returned (b : Bool) : Frame := if b then raw else #[.vacant,obj .ring]
def acquire (s : State) : Frame := #[obj s,.vacant,.vacant]

def settleOne (r : Context α) :=
  {r.advance .front with mem := Reference.release (Resident.value (r.d.itemAt .front)) r.mem}

theorem follows (r : Context α) (h : r.d.active) : settled (settleOne r) = settled r := by
  symm; rw [settled,r.valid.front h,Resident.settle,List.foldl_cons]; rfl

def values (whole : Bool) (x : Input α b) : Env Unit State where
  scalar _ := 0
  object
    | .item => Resident.value (x.val.d.itemAt .front)
    | .original => x.val.d.owner
    | .next => (x.val.d.next .front).owner
    | .ring => x.val.d.finish.owner
  policy := x.val.policy
  memory
    | 0 => x.val.mem
    | 1 => (settleOne x.val).mem
    | 2 => settled x.val
    | _ => releaseMem x.val
  units := if whole then releaseCost x.val.d else x.val.d.cost
abbrev env (whole b : Bool) := World.structured (values (α:=α) whole (b:=b))
def choose (r : Context α) : Input α (classify r) := ⟨r,rfl⟩

theorem reduced (d : Cursor α) (h : d.Valid) (active : d.active) :
    releaseCost (d.next .front)+1 = releaseCost d := by
  have n := h.decreased .front active
  let a := if d.width=0 then 0 else min d.selected.first d.excess
  change (d.next .front).left+a+1=d.left+a; omega

theorem closes (d : Cursor α) (h : ¬d.active) : d.cost ≤ releaseCost d := by
  simp only [Cursor.cost,releaseCost,h,false_or]; omega

def out (r : Context α) : Slots := #[none,some r.d.finish.owner]
def closeAll (r : Context α) : Call :=
  ⟨Close.params r.d,r.mem,r.policy,releaseCost r.d,true,out r,settled r⟩

def scheme : Flow.Scheme (Input α) Unit Part where
  world := env false
  site _ := ⟨0,acquire .original,0⟩
  result _ x := ⟨true,out x.val,settled x.val⟩
  potential _ x := releaseCost x.val.d+1
  target b := if b then .more ⟨0,acquire .next,1⟩ else .done ⟨true,returned false,0⟩

theorem sound : (scheme (α:=α)).sound := by
  intro b x
  cases b
  · refine ⟨?_,Nat.succ_le_succ (closes x.val.d (done x))⟩
    change Flow.End.mk true (out x.val) (settled x.val) = _
    rw [settled,(x.val.valid.exhausted (done x) .front).1]; rfl
  · refine ⟨⟨_,choose (settleOne x.val)⟩,rfl,?_,rfl,?_⟩
    · exact congrArg (Flow.End.mk true (out x.val)) (follows x.val (live x))
    · change x.val.d.cost+1+(releaseCost (x.val.d.next .front)+1) ≤ releaseCost x.val.d+1
      have z : x.val.d.cost = 0 := if_pos (Or.inl (live x))
      have n := reduced _ x.val.valid (live x)
      omega

theorem close (x : Input α b) :
    (env false b x).slots (returned b) = Close.result x.val ∧ decide (¬x.val.d.active) = !b := by
  cases b
  · simp [Close.result,done x]; rfl
  · simp [Close.result,live x]; rfl

theorem get (x : Input α b) :
    (env false b x).slots (step b) = (advanceRaw .front x.val).out ∧ (advanceRaw .front x.val).ok=b := by
  unfold advanceRaw
  cases b
  · obtain ⟨_,eq,same⟩ := x.val.valid.exhausted (done x) .front
    simp [eq,same]; rfl
  · simp [x.val.valid.read (live x)]; rfl

end Dispose

end Drain

end Vive.Core.Reference.Library.WordDeque
