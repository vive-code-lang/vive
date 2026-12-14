-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Model

/-! A sparse rotation keeps the requested payload live across the
    chosen directional loop. Every iteration discharges one turn
    of the remaining logical list rotation. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

structure Run (α : Type) [Resident α] where
  r : Request α
  k : Nat
  fits : k ≤ r.deq.len
  spare : r.deq.len < r.deq.cap
  saved : Slots

def Run.enter (q dir : Operation) (r : Request α) (h : route q r = .sparse dir false) (saved : Slots) : Run α :=
  ⟨r,amount q r dir,amount_le (holds h).1,(holds h).2.2.1,saved⟩
theorem Run.live (x : Run α) (nz : x.k ≠ 0) : 0 < x.r.deq.len := by have := x.fits; omega
def Run.step (x : Run α) (q : Operation) (nz : x.k ≠ 0) (saved : Slots) : Run α where
  r := {x.r with deq := one q x.r.deq,valid := valid q x.r.valid (x.live nz)}
  k := x.k-1
  fits := by change x.k-1 ≤ (one q x.r.deq).len; simp; have := x.fits; omega
  spare := by change (one q x.r.deq).len < (one q x.r.deq).cap; simpa using x.spare
  saved

def Run.final (q : Operation) (x : Run α) := turn q x.r.deq x.k
theorem Run.remains (x : Run α) (nz : x.k ≠ 0) (q : Operation) (saved) :
    (x.step q nz saved).final q = x.final q := by
  change turn q (one q x.r.deq) (x.k-1) = turn q x.r.deq x.k
  rw [steps q x.r.valid (by have := x.fits; omega),show x.k-1+1 = x.k by omega]

def boundary (v : Ring α) : Operation → Bool
  | .left => decide (v.head+1 = v.cap)
  | .right => decide (v.head = 0)

inductive Move where | stop | step (edge : Bool)
  deriving DecidableEq
def event (q : Operation) (x : Run α) := if x.k = 0 then Move.stop else .step (boundary x.r.deq q)
theorem active (x : Run α) (h : event d x = .step b) : x.k ≠ 0 ∧ boundary x.r.deq d = b := by
  unfold event at h
  split at h
  · contradiction
  · exact ⟨by assumption,Move.step.inj h⟩
theorem stopped (x : Run α) (h : event d x = .stop) : x.k = 0 := by
  unfold event at h; split at h <;> first | assumption | contradiction

inductive Phase where | start (r : Route) | loop (dir : Operation) (e : Move)
  deriving DecidableEq
def Phase.all : List Phase :=
  [Route.invalid,.skip,.full,.sparse .left false,.sparse .right false,.sparse .left true,.sparse .right true].map Phase.start ++
    Operation.all.flatMap fun dir => [Phase.loop dir .stop,.loop dir (.step false),.loop dir (.step true)]
theorem Phase.covers (s : Phase) : s ∈ Phase.all := by
  cases s with
  | start r => rcases r with _ | _ | _ | ⟨(_ | _),(_ | _)⟩ <;> decide
  | loop d e => cases d <;> rcases e with _ | (_ | _) <;> decide

def Input (α : Type) [Resident α] (q : Operation) : Phase → Type
  | .start t => Sample (route (α:=α) q) t
  | .loop d e => Sample (event (α:=α) d) e
def initial (q : Operation) (r : Request α) : Input α q (.start (route q r)) := ⟨r,rfl⟩
def node (q dir : Operation) (x : Run α) : Input α q (.loop dir (event dir x)) := ⟨x,rfl⟩
def request (q : Operation) : (s : Phase) → Input α q s → Request α
  | .start _,x => x.val | .loop ..,x => x.val.r
def remaining (q : Operation) : (s : Phase) → Input α q s → Nat
  | .start _,_ => 0 | .loop ..,x => x.val.k
def saved (q : Operation) : (s : Phase) → Input α q s → Slots
  | .start _,_ => #[] | .loop ..,x => x.val.saved
/-- The parent needs an entry, an exit and at most eleven individual
    steps. A call to the interval worker uses five steps of that
    budget for its own entry, exit and up to three pieces. -/
def budget (q : Operation) : (s : Phase) → Input α q s → Nat
  | .start _,_ => 13 | .loop ..,x => x.val.k+1
def Phase.units : Phase → Nat | .start (.sparse _ true) => 5 | _ => 0
def phasePc : Operation → Nat | .left => 18 | .right => 28

def params (q : Operation) (v : Ring α) (count : UInt64) := #[some v.owner,word count,word q.reverse]
def goal (q : Operation) : (s : Phase) → Input α q s → Flow.End Slots Memory
  | .start _,x => ⟨decide (enabled x.val),params q (q.result x.val) x.val.a,x.val.mem⟩
  | .loop d _,x => ⟨true,params q (x.val.final d) x.val.r.a,x.val.r.mem⟩

end Rotate

end Vive.Core.Reference.Library.WordDeque
