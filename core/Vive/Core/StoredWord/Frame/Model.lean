-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.FrameJoin

namespace Vive.Core.StoredWord

/-- Incoming bounds for a program point. Small rows are flat. Updating one
    slot in a wide row shares all the other leaves with the preceding point.
    Zero denotes the full word range, which absorbs every incoming bound. -/
inductive Frame where
  | unknown (width : Nat)
  | leaf (values : Array Nat)
  | split (width : Nat) (left right : Frame)
  deriving Inhabited, DecidableEq

namespace Frame

private def equal (a b : Frame) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a,b with
    | .split n l r, .split m x y =>
      letI := equal l x
      letI := equal r y
      decidable_of_iff (n = m ∧ l = x ∧ r = y) (by simp)
    | .leaf xs, .leaf ys =>
      letI := withPtrEqDecEq xs ys fun _ => decidable_of_iff (xs == ys) beq_iff_eq
      decidable_of_iff (xs = ys) (by simp)
    | a,b => instDecidableEqFrame a b

@[csimp] private theorem shared_eq : instDecidableEqFrame = equal := Subsingleton.elim _ _

def size : Frame → Nat
  | .unknown n | .split n .. => n
  | .leaf xs => xs.size

def get? (row : Frame) (i : Nat) : Option Nat :=
  match row with
  | .unknown n => if i < n then some 0 else none
  | .leaf xs => xs[i]?
  | .split n a b => if i < n/2 then a.get? i else b.get? (i-n/2)

-- Collapse fully unknown subtrees so they absorb later joins immediately.
def block (xs : Array Nat) : Frame :=
  if xs.all (· == 0) then .unknown xs.size else .leaf xs

def branch (n : Nat) (a b : Frame) : Frame :=
  match a,b with
  | .unknown l,.unknown r => if l = n/2 ∧ r = n-n/2 then .unknown n else .split n a b
  | _,_ => .split n a b

def singleton (n i code : Nat) : Frame :=
  if n ≤ 32 then .leaf ((Array.replicate n 0).setIfInBounds i code) else
  if i < n/2 then .split n (singleton (n/2) i code) (.unknown (n-n/2))
  else .split n (.unknown (n/2)) (singleton (n-n/2) (i-n/2) code)
termination_by n
decreasing_by all_goals omega

def put (row : Frame) (i code : Nat) : Frame :=
  match row with
  | .unknown n => if code == 0 || n ≤ i then row else singleton n i code
  | .leaf xs => if xs[i]? == some code then row else
    let next := xs.setIfInBounds i code
    if code == 0 then block next else .leaf next
  | .split n a b =>
    if i < n/2 then branch n (a.put i code) b
    else branch n a (b.put (i-n/2) code)

/-- Return an edit of the incoming leaf only when its joined bound differs.
    The merge policy sees positive codes that increase a known bound. -/
@[inline] def edit (grow : Nat → Option Nat) (prior : Unit → Nat) (next : Nat) : Option Nat :=
  if next == 0 then none else
  let old := prior ()
  if old == 0 || next < old then some old
  else if old < next then grow next else none

def slot (grow : Nat → Option Nat) (a b : Nat) := (edit grow (fun _ => a) b).getD b

@[specialize] def merge (grow : Nat → Option Nat) (a b : Frame) : Frame :=
  if a == b then a else
    match a,b with
    | .leaf l, .leaf r =>
      block (Analysis.FrameJoin.zipWith (slot grow) (edit grow) (fun _ _ => rfl) l r)
    | .split n l r, .split m x y =>
      if n == m then branch n (merge grow l x) (merge grow r y) else .unknown n
    | _,_ => .unknown a.size

def join (a b : Frame) := merge (fun _ => none) a b

end Frame
end Vive.Core.StoredWord
