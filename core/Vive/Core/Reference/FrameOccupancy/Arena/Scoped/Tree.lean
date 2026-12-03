-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Stack

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Interleaving
open Scheduler (Task Activation)
open Machine

def target (p : Checked) (q : CheckedProc) (arm : Parallel.Arm) := (p.findProc? arm.name).getD q

theorem target_eq (h : findProc p arm.name = .ok child) : target p q arm = child := by rw [target,Hosted.found h]; rfl

/-- Count the tickets of every worker, including the ones waiting
    for a join and those in a completed but unpublished result frame. -/
def holdings (p : Checked) (q : CheckedProc) : Task → Counts
  | .active a => worker a.frame a.stack
  | .returned (.returned _ slots) .. => count q.decl slots
  | .returned (.fault _) .. => nothing
  | .joining a fork _ l r =>
      plus (holdings p (target p q fork.left) l)
        (plus (holdings p (target p q fork.right) r) (worker a.frame a.stack))

/-- The exterior of each active worker includes its siblings and
    suspended callers. An owner transferred to that worker has no
    conflicting loans in its exterior. -/
def Tree (p : Checked) (q : CheckedProc) : Task → Counts → Prop
  | .active a, other => Stack a.stack other
  | .returned .., other => Backed other
  | .joining a fork _ l r, other =>
      let left := target p q fork.left
      let right := target p q fork.right
      let outside := plus (worker a.frame a.stack) other
      Stack a.stack other ∧
      Tree p left l (plus (holdings p right r) outside) ∧
      Tree p right r (plus (holdings p left l) outside)

structure Reserved (p : Checked) (q : CheckedProc) (t : Task) (exterior : Counts) (tags : Tags) (m : Memory) : Prop where
  ledger : Ledger tags m (plus (holdings p q t) exterior)
  tree : Tree p q t exterior

private theorem Shift.prepend {f g room fixed : Counts} (h : Shift f g (plus room fixed)) : Shift (plus fixed f) (plus fixed g) room := by
  rw [plus_comm fixed f,plus_comm fixed g]
  rw [plus_comm room fixed] at h
  exact h.extend

theorem Tree.shift (before : Tree p q t exterior) (side : Shift exterior later (holdings p q t)) :
    Tree p q t later := by
  induction t generalizing q exterior later with
  | active => exact Stack.shift before (side.narrow (.right _ _))
  | returned => exact side.backed before
  | joining a fork cut l r left right =>
    simp only [holdings] at side
    have room := (side.narrow (.right _ _)).narrow (.right _ _)
    refine ⟨before.1.shift (room.narrow (.right _ _)),left before.2.1 ?_,right before.2.2 ?_⟩
    · simpa only [plus_assoc] using side.prepend
    · rw [plus_swap] at side
      simpa only [plus_assoc] using side.prepend

variable {c : Arena.Certificate src p entry}

theorem Certificate.needs (law : Certificate c) (forest : Forest c policy q args task)
    (ledger : Ledger tags m (plus (holdings p q task) exterior)) (tree : Tree p q task exterior) :
    Needs tags m task := by
  induction forest generalizing exterior with
  | done => trivial
  | active here => exact law.requires here ledger tree
  | joining _ _ lf rf _ _ left right =>
    simp only [Tree,holdings,target_eq lf,target_eq rf,plus_assoc] at tree ledger
    exact ⟨left ledger tree.2.1,right (by rw [plus_swap]; exact ledger) tree.2.2⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
