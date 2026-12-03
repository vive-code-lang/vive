-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The search for the first repeated word alternates two borrowed
    slots. Its invariant tracks the position of the prior word and
    the earliest equal pair still present in the unread suffix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Scan

inductive Hand where | initial | left | right
  deriving DecidableEq
def Hand.next : Hand → Hand | .right => .left | _ => .right
def Hand.pc : Hand → Nat | .right => 8 | _ => 2

inductive Event where | stop | equal | distinct
  deriving DecidableEq
inductive Phase where | start (present : Bool) | scan (side : Hand) (read : Event)
  deriving DecidableEq

def Phase.all : List Phase :=
  [.start false,.start true] ++ [Hand.initial,.left,.right].flatMap fun hand =>
    [Phase.scan hand .stop,.scan hand .equal,.scan hand .distinct]
theorem Phase.covers (s : Phase) : s ∈ Phase.all := by
  cases s with
  | start b => cases b <;> decide
  | scan hand read => cases hand <;> cases read <;> decide

structure Point where
  r : Request
  i : Nat

namespace Point
def start (r : Request) : Point := ⟨r,0⟩
def next (x : Point) : Point := ⟨x.r,x.i+1⟩
abbrev vec (x : Point) := x.r.vec
def live (x : Point) := x.i < x.vec.len
instance (x : Point) : Decidable x.live := inferInstanceAs (Decidable (_ < _))
def prior (x : Point) := x.vec.get x.i
def test (x : Point) :=
  if x.next.live then if x.prior = x.next.prior then Event.equal else .distinct else .stop

def answer (x : Point) := (first (x.vec.tail x.i)).map (x.i+·)
def cost (phase : Phase) (x : Point) :=
  match phase with | .start _ => x.vec.len+1 | .scan .. => x.vec.len-x.i

theorem answer_start (r : Request) : (start r).answer = find r.vec := by
  simp [start,answer,find,vec]

theorem missing {x : Point} (h : ¬x.live) : x.answer = none := by
  have len := Buffer.tail_length x.vec x.i
  have eq : x.vec.tail x.i = [] := List.length_eq_zero_iff.mp (by unfold live at h; omega)
  simp [answer,eq,first]

theorem ended {x : Point} (prev : x.live) (h : ¬x.next.live) : x.answer = none := by
  have len := Buffer.tail_length x.vec (x.i+1)
  change ¬x.i+1 < x.vec.len at h
  have eq : x.vec.tail (x.i+1) = [] := List.length_eq_zero_iff.mp (by omega)
  rw [answer,Buffer.tail_live prev,eq]; rfl

theorem reads {x : Point} (prev : x.live) (h : x.next.live) :
    x.answer = if x.prior = x.next.prior then some x.i else x.next.answer := by
  change x.i+1 < x.vec.len at h
  unfold answer
  simp only [prior,next]
  change Option.map (x.i+·) (first (x.vec.tail x.i)) =
    if x.vec.get x.i = x.vec.get (x.i+1) then some x.i else Option.map (x.i+1+·) (first (x.vec.tail (x.i+1)))
  rw [Buffer.tail_live prev,Buffer.tail_live h,first]
  split
  · rfl
  · cases first (x.vec.get (x.i+1) :: x.vec.tail (x.i+1+1)) <;> simp; omega

def compatible (x : Point) : Phase → Prop
  | .start present => x.i = 0 ∧ decide x.live = present
  | .scan _ event => x.live ∧ x.test = event
end Point

abbrev Input (s : Phase) := {x : Point // x.compatible s}
def present (r : Request) := decide (Point.start r).live
def begin_ (r : Request) : Input (.start (present r)) := ⟨Point.start r,rfl,rfl⟩
def look (x : Point) (h : x.live) (side : Hand) : Input (.scan side x.test) := ⟨x,h,rfl⟩

theorem stopped (x : Input (.scan side .stop)) : ¬x.val.next.live := by
  have h := x.property.2
  unfold Point.test at h
  split at h
  · split at h <;> contradiction
  · assumption

theorem equal (x : Input (.scan side .equal)) : x.val.next.live ∧ x.val.prior = x.val.next.prior := by
  have h := x.property.2
  unfold Point.test at h
  split at h
  · split at h <;> simp_all
  · contradiction

theorem distinct (x : Input (.scan side .distinct)) : x.val.next.live ∧ x.val.prior ≠ x.val.next.prior := by
  have h := x.property.2
  unfold Point.test at h
  split at h
  · split at h <;> simp_all
  · contradiction

def args (v : Buffer) := #[some v.view,none]
def output (v : Buffer) (answer : Option Nat) := #[some v.view,answer.map fun i => Value.word i.toUInt64]

end Scan

end Dedup

end Vive.Core.Reference.Library.WordVector
