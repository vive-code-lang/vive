-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core.SSA.Builder

/-- A sparse vector with a default for an entire subtree. Keys in each
    child are numbered from zero, with the two children interleaved. -/
inductive FrameTree (α : Type) where
  | uniform (x : α)
  | node (x : α) (left right : FrameTree α)

namespace FrameTree

@[inline] def root : FrameTree α → α
  | .uniform x | .node x .. => x
@[inline] private def left : FrameTree α → FrameTree α
  | s@(.uniform _) => s | .node _ t _ => t
@[inline] private def right : FrameTree α → FrameTree α
  | s@(.uniform _) => s | .node _ _ t => t

def get : FrameTree α → Nat → α
  | .uniform x,_ => x
  | .node x _ _,0 => x
  | .node _ l r,k+1 => if k % 2 = 0 then get l (k/2) else get r (k/2)

private theorem zero (s : FrameTree α) : s.get 0 = s.root := by cases s <;> rfl

private theorem next (s : FrameTree α) (k : Nat) :
    s.get (k+1) = if k % 2 = 0 then s.left.get (k/2) else s.right.get (k/2) := by
  cases s <;> simp [get,left,right]

def set (s : FrameTree α) (i : Nat) (v : α) : FrameTree α :=
  match i with
  | 0 => .node v s.left s.right
  | k+1 => if k % 2 = 0 then .node s.root (set s.left (k/2) v) s.right
    else .node s.root s.left (set s.right (k/2) v)
termination_by i
decreasing_by all_goals omega

@[simp] theorem get_set (s : FrameTree α) (i j : Nat) (v : α) :
    (s.set i v).get j = if i = j then v else s.get j := by
  induction i using Nat.strongRecOn generalizing s j with
  | ind i ih =>
    cases i with
    | zero =>
      rw [set]; cases j with
      | zero => simp [get]
      | succ n => rw [next s]; simp [get]
    | succ k =>
      rw [set]; have rec_ := ih (k/2) (by omega)
      cases j with
      | zero => rw [zero s]; split <;> simp [get]
      | succ n =>
        rw [next s n]
        by_cases eq : k % 2 = n % 2
        · have halves : (k/2 = n/2) ↔ k = n := by omega
          by_cases left_ : n % 2 = 0 <;> simp [get,eq,left_,rec_,halves]
        · have ne : k ≠ n := by omega
          by_cases left_ : k % 2 = 0
          · simp [get,left_,show n % 2 ≠ 0 by omega,ne]
          · simp [get,left_,show n % 2 = 0 by omega,ne]

/-- Keep a shared definition, ignoring a return to the unfinished block
    itself. A disagreement can be resolved separately for each read. -/
inductive Choice (conflict self old x y : α) : α → Prop where
  | defer : Choice conflict self old x y conflict
  | keep (h : y = x ∨ y = self ∨ y = old) : Choice conflict self old x y x
  | take (h : x = self) : Choice conflict self old x y y

@[inline] private def choose [DecidableEq α] (conflict self x y : α) :
    {z // ∀ old, Choice conflict self old x y z} :=
  if h : x = y then ⟨x,fun _ => .keep (.inl h.symm)⟩
  else if h : x = self then ⟨y,fun _ => .take h⟩
  else if h : y = self then ⟨x,fun _ => .keep (.inr (.inl h))⟩
  else ⟨conflict,fun _ => .defer⟩

@[inline] private def branched : FrameTree α → Bool | .uniform _ => false | .node .. => true

@[inline] private def isUniform [DecidableEq α] (a : FrameTree α) (v : α) : Decidable (a = .uniform v) :=
  match a with
  | .uniform x => decidable_of_iff (x = v) (by simp)
  | .node .. => isFalse (by simp)

/-- Skip shared subtrees at every depth when comparing frames. -/
private def same [DecidableEq α] (a b : FrameTree α) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | .uniform x, .uniform y => decidable_of_iff (x = y) (by simp)
    | .node x l r, .node y s t =>
      letI := same l s
      letI := same r t
      decidable_of_iff (x = y ∧ l = s ∧ r = t) (by simp)
    | .uniform _, .node .. | .node .., .uniform _ => isFalse (by simp)

abbrev Merged (conflict self : α) (old a b : FrameTree α) :=
  {t : FrameTree α // ∀ i, Choice conflict self (old.get i) (a.get i) (b.get i) (t.get i)}

/-- Fold the next input into the accumulated row. Where this input and
    the last one share a subtree, the accumulated names already cover it.
    If a returning edge changed a few slots in a provisional row, descend
    through those slots to recover the surviving definitions. -/
def merge [DecidableEq α] (conflict self : α) (old a b : FrameTree α) : Merged conflict self old a b :=
  letI := isUniform a self
  letI := isUniform b self
  letI := same old b
  if eq : old = b then ⟨a,fun _ => .keep (.inr (.inr (by rw [eq])))⟩
  else if eq : a = .uniform self then ⟨b,fun _ => .take (by rw [eq]; rfl)⟩
  else if eq : b = .uniform self then ⟨a,fun _ => .keep (.inr (.inl (by rw [eq]; rfl)))⟩
  else if leaves : !a.branched && !b.branched then
    let x := choose conflict self a.root b.root
    ⟨.uniform x.val,by
      intro i
      cases a <;> cases b <;> simp [branched] at leaves
      exact x.property _⟩
  else
    let x := choose conflict self a.root b.root
    let l := merge conflict self old.left a.left b.left
    let r := merge conflict self old.right a.right b.right
    ⟨.node x.val l.val r.val,by
      intro i
      cases i with
      | zero => rw [zero a,zero b]; exact x.property _
      | succ k =>
        rw [next a, next b, next old]
        simp only [get]
        split <;> first | exact l.property _ | exact r.property _⟩
termination_by sizeOf a + sizeOf b
decreasing_by all_goals cases a <;> cases b <;> simp [branched] at leaves <;> simp [left,right] <;> omega

/-- Substitute the parent's cells wherever the pending source survives. -/
def fill [DecidableEq α] (pending : α) (row parent : FrameTree α) :
    {t : FrameTree α // ∀ i, t.get i = if row.get i = pending then parent.get i else row.get i} :=
  match row with
  | .uniform x =>
    if h : x = pending then ⟨parent,fun _ => by simp [get,h]⟩ else ⟨.uniform x,fun _ => by simp [get,h]⟩
  | .node x a b =>
    let y := if x = pending then parent.root else x
    let l := fill pending a parent.left
    let r := fill pending b parent.right
    ⟨.node y l.val r.val,by
      intro i
      cases i with
      | zero => rw [zero parent]; rfl
      | succ k =>
        rw [next parent]
        simp only [get]
        by_cases even : k % 2 = 0
        · simpa [even] using l.property (k/2)
        · simpa [even] using r.property (k/2)⟩

end FrameTree

end Vive.Core.SSA.Builder
