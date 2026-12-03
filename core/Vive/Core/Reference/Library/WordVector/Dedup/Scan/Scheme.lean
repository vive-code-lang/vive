-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Scan.Model
import Vive.Core.Reference.Library.Adapter.Structure

/-! The scan reaches its next comparison after a distinct pair, or
    returns the initial position of the first equal pair on a hit. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Scan

inductive Mark where | prior | next | pos | inc | index
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Unit)
abbrev Frame := Structured Mark Unit

def view : Slot := .object (.atom ())
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (n : Mark) : Slot := .word (.ref n)
def loan (n : Mark) : Slot := .object (.ref (.word (.ref n)))

def values (x : Input k) : Env Mark Unit where
  scalar
    | .prior => x.val.prior | .next => x.val.next.prior
    | .pos => x.val.next.i.toUInt64 | .inc => x.val.next.next.i.toUInt64
    | .index => x.val.i.toUInt64
  object _ := x.val.vec.view
  policy := x.val.r.policy
  memory _ := x.val.r.mem

abbrev env (x : Input k) := (values x).structured

def Hand.slots (v pos : Slot) : Hand → Frame
  | .initial => #[view,.vacant,v,.vacant,.vacant,pos]
  | .left => #[view,.vacant,v,.vacant,lit 0,pos]
  | .right => #[view,.vacant,.vacant,v,lit 0,pos]

def source : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,#[view,.vacant,.vacant,.vacant,.vacant,.vacant],0⟩
  | .scan side _ => ⟨side.pc,side.slots (loan .prior) (reg .pos),0⟩

def target : Phase → Flow.Target Frame Nat
  | .start true => .more ⟨2,Hand.initial.slots (loan .prior) (lit 1),0⟩
  | .start false | .scan _ .stop => .done ⟨false,#[view,.vacant],0⟩
  | .scan _ .equal => .done ⟨true,#[view,reg .index],0⟩
  | .scan side .distinct => .more ⟨side.next.pc,side.next.slots (loan .next) (reg .inc),0⟩

def outcome (x : Point) : Flow.End Slots Memory := ⟨x.answer.isSome,output x.vec x.answer,x.r.mem⟩

def scheme : Flow.Scheme Input Mark (Payload Mark Unit) where
  world _ := env
  site := source
  result _ x := outcome x.val
  potential phase x := x.val.cost phase
  target := target

theorem sound : scheme.sound := by
  intro k x
  cases k with
  | start present =>
    cases present
    · have miss : ¬x.val.live := of_decide_eq_false x.property.2
      constructor
      · change outcome x.val = _
        rw [outcome,Point.missing miss]; rfl
      · exact Nat.succ_le_succ (Nat.zero_le _)
    · have hit : x.val.live := of_decide_eq_true x.property.2
      refine ⟨⟨_,look x.val hit .initial⟩,rfl,rfl,?_,?_⟩
      · change (Flow.Site.mk 2 #[some x.val.vec.view,none,some (.reference (.word x.val.prior)),none,none,
          word (x.val.i+1).toUInt64] x.val.r.mem) = _
        rw [x.property.1]; rfl
      · change 1+(x.val.vec.len-x.val.i) ≤ x.val.vec.len+1; omega
  | scan hand event =>
    have lt : x.val.i < x.val.vec.len := x.property.1
    cases event
    · constructor
      · change outcome x.val = _
        rw [outcome,Point.ended lt (stopped x)]; rfl
      · change 1 ≤ x.val.vec.len-x.val.i; omega
    · obtain ⟨present,eq⟩ := equal x
      constructor
      · change outcome x.val = _
        rw [outcome,Point.reads lt present,if_pos eq]; rfl
      · change 1 ≤ x.val.vec.len-x.val.i; omega
    · obtain ⟨present,ne⟩ := distinct x
      refine ⟨⟨_,look x.val.next present hand.next⟩,rfl,?_,?_,?_⟩
      · change outcome x.val.next = outcome x.val
        simp only [outcome,Point.reads lt present,if_neg ne]; rfl
      · cases hand <;> rfl
      · change 1+(x.val.vec.len-(x.val.i+1)) ≤ x.val.vec.len-x.val.i; omega

end Scan

end Dedup

end Vive.Core.Reference.Library.WordVector
