-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Tree

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

open Scheduler (Task Activation)

/-- Select an activation in launch order. Each join's right arm
    is the next child, with later children on its left. -/
def leaf : Task → Nat → Option Activation
  | .active a,0 => some a
  | .joining _ _ _ _ (.active child),0 => some child
  | .joining _ _ _ rest _,i+1 => leaf rest i
  | _,_ => none

def forward (arm : Parallel.Arm) (slot : Nat) :=
  (arm.slots[slot]?).filter (2 ≤ ·)

theorem Gate.forward {i j cut : Nat} (g : Gate p q dir rest.size) (f : forward arm i = some j)
    (read : (supplied base cut.toUInt64 rest)[j]? = some val) :
    (g.inputs arm base cut rest)[i]? = some val := by
  unfold Partition.forward at f
  cases slot : arm.slots[i]? with
  | none => simp [slot] at f
  | some k =>
    simp [slot] at f
    obtain ⟨_,_⟩ := f
    subst k
    have bound : ¬ j < 2 := by omega
    have eq : (sent dir base cut rest)[j]? = some val := by
      simpa [supplied,sent,Array.getElem?_append,bound] using read
    unfold inputs
    rw [fetched slot]
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,entered eq]

/-- For a worker's physical slot, follow the compiled fork operands
    back to an original helper argument. Each gate prepares two new
    descriptors in slots zero and one and copies the later slots. -/
def Tree.origin {jobs : List Job} {fore : Option Job} {q : CheckedProc} {n : Nat}
    (tree : Tree p dir jobs fore q n) (worker slot : Nat) : Option Nat :=
  match tree with
  | .idle _ => none
  | .front _ => if worker = 0 then some slot else none
  | .more gate _ _ _ _ tail => match worker with
    | 0 => forward gate.site.right slot
    | i+1 => (tail.origin i slot).bind (forward gate.site.left)

def Tree.received (tree : Tree p dir jobs fore q n) (supplied : Slots) (task : Task) : Prop :=
  ∀ (i j k : Nat) val, tree.origin i j = some k → supplied[k]? = some val →
    ∃ a, leaf task i = some a ∧ a.frame.slots[j]? = some val

theorem Tree.receivedIdle {q : CheckedProc} (t : q.code[0]? = some (.ret true)) :
    (Tree.idle (p := p) (dir := dir) (argc := n) t).received inputs task := by
  intro i j k val eq _
  cases eq

theorem Tree.receivedFront (t : Names job q) :
    (Tree.front (p := p) (dir := dir) (argc := n) t).received args (.active (original q args stack banks saved)) := by
  intro i j k val eq hit
  cases i <;> simp [Tree.origin] at eq
  subst k
  exact ⟨_,rfl,entered hit⟩

theorem Tree.receivedFork {rest : Slots} {gate : Gate p q dir rest.size}
    {tail : Tree p dir jobs fore gate.next.proc gate.site.left.slots.length}
    {target : Names job gate.child.proc} {receives : gate.site.right.slots[job.slot]? = some 1}
    {moves : Sends gate.site.left.slots (rootSlot jobs fore)} {pivots : Passes gate.site.left.slots jobs.length}
    (carried : tail.received (gate.nextArgs base pivot rest) tasks) :
    (Tree.more gate target receives moves pivots tail).received (supplied base pivot.toUInt64 rest)
      (.joining parked site grant tasks (.active (original gate.child.proc (gate.childArgs base pivot rest) [] banks []))) := by
  intro i j k val eq read
  cases i with
  | zero => exact ⟨_,rfl,entered (gate.forward eq read)⟩
  | succ i =>
    change (tail.origin i j).bind (forward gate.site.left) = some k at eq
    cases get : tail.origin i j <;> simp [get] at eq
    exact carried i j _ val get (gate.forward eq read)

end Vive.Compiler.Correspondence.Tasks.Partition
