-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Model

/-! Represent the frame before and after the private reallocator.
    Each successful branch reconstructs the same logical sequence
    on its new backing, with the selected head. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Reserve
open Adapter

namespace Reallocate

structure Input where
  r : Request
  width : Nat
  exact : Bool
  valid : r.deq.Growth width

namespace Input
abbrev ring (x : Input) := x.r.deq
def outcome (x : Input) := resultAt x.r x.width x.exact
def extra (x : Input) := x.ring.extra x.width
def dest (x : Input) := x.ring.dest x.width
def flag (x : Input) : UInt64 := if x.exact then 1 else 0
def args (x : Input) (v : Ring) :=
  #[some v.image.storage,word v.head.toUInt64,word v.cap.toUInt64,word x.width.toUInt64,word x.flag]
def spec (x : Input) : Call :=
  ⟨x.args x.ring,x.r.mem,x.r.policy,0,x.outcome.ok,x.args x.outcome.deq,x.outcome.mem⟩

theorem prepared (x : Input) :
    x.ring.cap < 2^64 ∧ x.ring.head < 2^64 ∧ x.ring.high < 2^64 ∧ x.ring.low < 2^64 ∧
    x.width < 2^64 ∧ x.extra < 2^64 ∧ x.dest < 2^64 := by
  have old : x.ring.cap < 2^64 := x.r.valid.word
  have head : x.ring.head ≤ x.ring.cap := x.r.valid.head_le
  have low : x.ring.low ≤ x.ring.head := x.r.valid.low_le
  have fit : x.width < 2^64 := fits x.valid.fits
  unfold extra dest Ring.extra Ring.dest Ring.high
  omega
end Input

structure Case where
  mode : Tests
  ok : Bool
  deriving DecidableEq
def classify (x : Input) : Case := ⟨tests x.r x.width x.exact,x.outcome.ok⟩
abbrev Ready := Sample classify
theorem Ready.mode (x : Ready s) : tests x.val.r x.val.width x.val.exact = s.mode := congrArg Case.mode x.property
theorem Ready.way (x : Ready s) : Reserve.mode x.val.r x.val.width x.val.exact = s.mode.run := congrArg Tests.run x.mode
theorem Ready.ok (x : Ready s) : x.val.outcome.ok = s.ok := congrArg Case.ok x.property
theorem Ready.flag (x : Ready s) : x.val.exact = s.mode.exact := congrArg Tests.exact x.mode

inductive Mark where | head | cap | newCap | len | high | low | extra | dst
  deriving DecidableEq
inductive State where | incoming | extended | low | high
  deriving DecidableEq
abbrev Frame := Template Mark State
abbrev Slot := Symbol Mark State
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)

def values (x : Input) : Mark → Nat
  | .head => x.ring.head | .cap => x.ring.cap | .newCap => x.width | .len => x.ring.len
  | .high => x.ring.high | .low => x.ring.low | .extra => x.extra | .dst => x.dest
theorem fits (x : Input) (k : Mark) : values x k < 2^64 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := x.prepared
  have len := x.r.valid.length
  cases k <;> assumption

def images (x : Input) : State → Image
  | .incoming => x.ring.image | .extended => x.ring.enlarged x.width
  | .low => x.ring.lower x.width | .high => x.ring.higher x.width

def env (x : Ready s) : Env Mark State where
  scalar k := (values x.val k).toUInt64
  object k := (images x.val k).storage
  policy := x.val.r.policy
  memory i := if i = 0 then x.val.r.mem else x.val.outcome.mem

private def form (c : Case) (v : State) (front size : Mark) : Frame :=
  #[.object v,reg front,reg size,reg .newCap,lit (if c.mode.exact then 1 else 0)]
private def initial (s : Case) := form s .incoming .head .cap
private def after (s : Case) := match s.mode.run with
  | .linear => form s .extended .head .newCap
  | .low => form s .low .head .newCap
  | .high => form s .high .dst .newCap
def pattern (s : Case) : Pattern Mark State := ⟨initial s,s.ok,if s.ok then after s else initial s,1⟩

private theorem interpret (x : Ready s) :
    (env x).slots (form s v a b) =
      #[some (images x.val v).storage,word (values x.val a).toUInt64,word (values x.val b).toUInt64,word x.val.width.toUInt64,word x.val.flag] := by
  rw [Input.flag,x.flag]; rfl

private theorem incoming (x : Ready s) : (env x).slots (initial s) = x.val.args x.val.ring := interpret x

private theorem moved (x : Ready s) :
    (env x).slots (after s) = x.val.args (Reserve.after x.val.r x.val.width x.val.exact) := by
  unfold after Reserve.after
  rw [←x.way]
  cases h : Reserve.mode x.val.r x.val.width x.val.exact
  all_goals dsimp only; rw [interpret]; unfold images
  · rw [x.val.valid.linear (linear h)]; rfl
  · rw [x.val.valid.low_result (low h)]; rfl
  · rw [x.val.valid.high_result (high h)]; rfl

theorem meaning (s : Case) (x : Ready s) : (pattern s).eval (env x) = x.val.spec := by
  have ok : (issue x.val.r x.val.width).1 = s.ok := x.ok
  have state : x.val.outcome.deq = if s.ok then Reserve.after x.val.r x.val.width x.val.exact else x.val.ring := by
    rw [←ok]; rfl
  simp only [pattern,Pattern.eval,Input.spec,incoming x,x.ok,state]
  cases s.ok <;> simp only [Bool.false_eq_true,↓reduceIte,incoming x,moved x] <;> rfl

end Reallocate

end Reserve

end Vive.Core.Reference.Library.WordDeque
