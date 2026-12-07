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
private def block (xs : Array Nat) : Frame :=
  if xs.all (· == 0) then .unknown xs.size else .leaf xs

private def branch (n : Nat) (a b : Frame) : Frame :=
  match a,b with
  | .unknown l,.unknown r => if l = n/2 ∧ r = n-n/2 then .unknown n else .split n a b
  | _,_ => .split n a b

private def singleton (n i code : Nat) : Frame :=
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

def map (f : Nat → Nat) : Frame → Frame
  | .unknown n => .unknown n
  | .leaf xs => block (xs.map f)
  | .split n a b => branch n (a.map f) (b.map f)

def joinValue (a b : Nat) := if a == 0 || b == 0 then 0 else max a b

def join (a b : Frame) : Frame :=
  if a == b then a else
    match a,b with
    | .leaf l, .leaf r =>
      block (Analysis.FrameJoin.zipWith joinValue
        (fun old y => if y != 0 && (old () == 0 || y < old ()) then some (old ()) else none)
        (by
          intro x y
          simp only [joinValue,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq]
          split <;> split <;> simp only [Option.getD_some,Option.getD_none] <;> omega) l r)
    | .split n l r, .split m x y =>
      if n == m then branch n (l.join x) (r.join y) else .unknown n
    | _,_ => .unknown a.size

private theorem get_singleton (n i code j : Nat) :
    (singleton n i code).get? j =
      if j < n then some (if i = j then code else 0) else none := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    rw [singleton]
    split
    · simp only [get?]
      by_cases point : i = j
      · subst j; simp [Array.getElem?_setIfInBounds_self]
      · simp [Array.getElem?_setIfInBounds_ne point,Array.getElem?_replicate,point]
    · split <;> simp only [get?]
      all_goals split
      · rw [ih (n/2) (by omega)]
        simp_all; omega
      · simp only [show i ≠ j by omega,if_false,show (j-n/2 < n-n/2) ↔ j<n by omega]
      · simp [show i ≠ j by omega,show j < n by omega]
      · rw [ih (n-n/2) (by omega)]
        have under : (j - n/2 < n-n/2) = (j < n) := propext (by omega)
        have eq : (i - n/2 = j-n/2) = (i = j) := propext (by omega)
        simp only [eq,under]

@[simp] private theorem get_block (xs : Array Nat) (i : Nat) : (block xs).get? i = xs[i]? := by
  unfold block
  split
  · rename_i all
    by_cases h : i < xs.size
    · have eq := Array.all_eq_true.mp all i h
      simp [get?,h,beq_iff_eq.mp eq]
    · simp [get?,h,getElem?_neg xs i h]
  · rfl

@[simp] private theorem get_branch (n : Nat) (a b : Frame) (i : Nat) :
    (branch n a b).get? i = if i < n/2 then a.get? i else b.get? (i-n/2) := by
  cases a <;> cases b <;> try rfl
  simp only [branch]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp only [get?]
    by_cases first : i < n/2
    · simp [first,show i < n by omega]
    · simp [first,show (i-n/2 < n-n/2) ↔ i<n by omega]
  · rfl

theorem get_put (f : Frame) (i j code : Nat) :
    (f.put i code).get? j = (f.get? j).map fun old => if i = j then code else old := by
  induction f generalizing i j with
  | unknown n =>
    by_cases z : code = 0
    · by_cases h : j < n <;> simp [put,get?,z,h]
    by_cases hi : n ≤ i
    · by_cases hj : j < n
      · simp [put,get?,hi,hj,show i ≠ j by omega]
      · simp [put,get?,hi,hj]
    · by_cases h : j < n <;> simp [put,get?,get_singleton,z,hi,h]
  | leaf xs =>
    have update : (xs.setIfInBounds i code)[j]? = (xs[j]?).map (fun old => if i = j then code else old) := by
      by_cases point : i = j
      · subst j
        rw [Array.getElem?_setIfInBounds_self]
        by_cases hit : i < xs.size
        · simp [hit]
        · simp [hit,getElem?_neg xs i hit]
      · simp [point]
    simp only [put,get?]
    split
    · by_cases eq : i = j <;> simp_all [get?]
    · split <;> simpa [get?] using update
  | split n a b la rb =>
    by_cases hi : i < n/2 <;> by_cases hj : j < n/2
    · simp [put,get?,hi,hj,la]
    · simp [put,get?,hi,hj,show i ≠ j by omega]
    · simp [put,get?,hi,hj,show i ≠ j by omega]
    · simp [put,get?,hi,hj,rb,show (i-n/2 = j-n/2) ↔ i = j by omega]

theorem get_map (row : Frame) (i : Nat) (f : Nat → Nat) (hz : f 0 = 0) :
    (row.map f).get? i = (row.get? i).map f := by
  induction row generalizing i with
  | unknown n => by_cases h : i < n <;> simp [h,map,get?,hz]
  | leaf xs => simp [map,get?,Array.getElem?_map]
  | split n a b l r => by_cases h : i < n/2 <;> simp [h,map,get?,l,r]

/-- A nonzero bound at a merge comes from both incoming paths. -/
theorem get_join (a b : Frame) (i code : Nat) (hit : (a.join b).get? i = some code)
    (narrow : code ≠ 0) : ∃ x y, a.get? i = some x ∧ b.get? i = some y ∧ joinValue x y = code := by
  induction a generalizing b i with
  | unknown n =>
    rw [join.eq_def] at hit
    split at hit <;> simp [get?,size] at hit <;> omega
  | leaf xs =>
    rw [join.eq_def] at hit
    split at hit
    · rename_i h
      rw [←beq_iff_eq.mp h]
      exact ⟨code,code,hit,hit,by simp [joinValue,narrow]⟩
    · cases b with
      | leaf ys =>
        simp only [get_block,get?,Array.getElem?_zipWith] at hit
        cases l : xs[i]? <;> cases r : ys[i]? <;> simp [l,r] at hit
        exact ⟨_,_,l,r,hit⟩
      | unknown | split => simp [get?] at hit; omega
  | split n x y l r =>
    rw [join.eq_def] at hit
    split at hit
    · rename_i h
      rw [←beq_iff_eq.mp h]
      exact ⟨code,code,hit,hit,by simp [joinValue,narrow]⟩
    · cases b with
      | split m z w =>
        simp only at hit
        split at hit
        · rename_i h
          have eq := beq_iff_eq.mp h
          subst m
          by_cases first : i < n/2
          · simp only [get_branch,get?,if_pos first] at hit ⊢
            exact l z i hit
          · simp only [get_branch,get?,if_neg first] at hit ⊢
            exact r w (i - n/2) hit
        · simp [get?] at hit; omega
      | unknown | leaf => simp [get?] at hit; omega

end Frame
end Vive.Core.StoredWord
