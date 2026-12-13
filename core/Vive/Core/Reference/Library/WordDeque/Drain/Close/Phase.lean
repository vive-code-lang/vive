-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Address

/-! A finish request either returns the input drain or places
    the survivor ring in the success slot. A loop starts only
    when the shorter side contains a resident that must move. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

inductive Route where | busy | same | travel (s : Side) (go : Bool)
  deriving DecidableEq
def route (x : Context α) := if x.d.active then Route.busy else if x.d.width=0 then .same
  else .travel x.d.side (decide (0<count x.d x.d.side))
structure Going (d : Cursor α) (s : Side) (b : Bool) : Prop where
  empty : ¬d.active
  width : 0<d.width
  side : d.side=s
  moves : decide (0<count d s)=b

def Holds (d : Cursor α) : Route → Prop
  | .busy => d.active
  | .same => ¬d.active ∧ d.width=0
  | .travel s b => Going d s b
variable {x : Context α}
theorem holds (h : route x = k) : Holds x.d k := by
  rw [←h]; unfold route
  split
  · assumption
  split
  · exact ⟨by assumption,by assumption⟩
  · exact ⟨by assumption,by omega,rfl,rfl⟩

variable {d : Cursor α} {s : Side}
theorem Going.count (h : Going d s b) (v : d.Valid) : d.cost = count d s := by
  have pos := h.width
  rw [Cursor.cost,if_neg (by simp [h.empty,Nat.ne_of_gt pos]),←shorter v,h.side]
theorem Going.finish (h : Going d s b) : d.finish = Cursor.shift d.base d.width s := by
  rw [Cursor.finish,if_neg (Nat.ne_of_gt h.width),h.side]
theorem Going.yes (h : Going d s true) : 0 < Close.count d s := of_decide_eq_true h.moves
theorem Going.no (h : Going d s false) : Close.count d s = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false h.moves)
def moving (t : Trip α s) := decide (1<t.count)
variable {t : Trip α s}
theorem more (h : moving t = true) : 1 < t.count := of_decide_eq_true h
theorem last (h : moving t = false) : t.count=1 := by
  have h' := of_decide_eq_false h
  have nz : 0 < t.count := t.active
  omega

inductive Phase where | start (t : Route) | loop (dir : Side) (b : Bool)
  deriving DecidableEq
def Phase.all : List Phase := [.start .busy,.start .same] ++ Side.all.flatMap fun s =>
  [.start (.travel s false),.start (.travel s true),.loop s false,.loop s true]
theorem Phase.covers (k : Phase) : k ∈ Phase.all := by
  cases k with
  | start t => cases t with
    | travel s b => cases s <;> cases b <;> decide
    | _ => decide
  | loop s b => cases s <;> cases b <;> decide
def Phase.dir : Phase → Side | .start (.travel s _) | .loop s _ => s | _ => .back
abbrev Start (α : Type) [Resident α] := Sample (route (α:=α))
abbrev Active (α : Type) [Resident α] (s : Side) := Sample (moving (α:=α) (s:=s))
def Input (α : Type) [Resident α] : Phase → Type | .start k => Start α k | .loop s b => Active α s b
def begin (x : Context α) : Input α (.start (route x)) := ⟨x,rfl⟩
def node (t : Trip α s) : Input α (.loop s (moving t)) := ⟨t,rfl⟩
def ctx : (k : Phase) → Input α k → Context α | .start _,x => x.val | .loop ..,x => x.val.x
def potential : (k : Phase) → Input α k → Nat | .start _,x => x.val.d.cost+1 | .loop ..,x => x.val.count
def saved : (k : Phase) → Input α k → Slots | .start _,_ => #[] | .loop ..,x => x.val.saved

def params (d : Cursor α) := #[some d.owner,none]
def out (v : Ring α) := #[none,some v.owner]
def result (x : Context α) := if x.d.active then params x.d else out x.d.finish
def goal : (k : Phase) → Input α k → Flow.End Slots Memory
  | .start _,x => ⟨decide (¬x.val.d.active),result x.val,x.val.mem⟩
  | .loop ..,x => ⟨true,out x.val.finish,x.val.x.mem⟩
def spec (x : Context α) : Call := ⟨params x.d,x.mem,x.policy,x.d.cost,decide (¬x.d.active),result x,x.mem⟩

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
