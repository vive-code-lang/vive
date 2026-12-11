-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Tree
import Vive.Core.Reference.Interleaving.Running

/-! Reconstruct local control and operand facts from the two
worker exits. Banks transfer in the same order as restored arguments. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}
variable {f : Parallel.Site} {lp rp : Bool} {xs ys : Slots} {l' r' : Rows}

def joinedSlots (s : Slots) (f : Parallel.Site) (xs ys : Slots) :=
  restoreArgs (restoreArgs (moveArgs s (f.left.slots ++ f.right.slots)) f.left.slots xs) f.right.slots ys

def joinedRows (banks : Rows) (f : Parallel.Site) (left right : Rows) :=
  restoreArgs (restoreArgs banks f.left.slots left) f.right.slots right

theorem Past.rejoin (h : Past env policy c pc s) (site : Parallel.site c pc = .ok f) :
    Past env policy c (f.continuation lp rp) (joinedSlots s f xs ys) := by
  refine Interleaving.replayJoin (trace := Past env policy c) site ?_ ?_ ?_
  · intro _ _ gate
    exact h.step (.scheduled gate .gate)
  all_goals intro _ _ _ _ _ call prior _; exact prior.step (.call call _ _)

theorem Match.rejoin (fixed : env.fixed = true) (prior : Match env policy a.proc b.proc pc full s ls rs)
    (site : Parallel.site b.proc pc = .ok f) (binds : Arms env b.proc pc full f)
    (left : keys l = keys l') (right : keys r = keys r')
    (ready₁ : Fulfilled env (some f.left.name) lp l) (ready₂ : Fulfilled env (some f.right.name) rp r) :
    Match env policy a.proc b.proc (f.continuation lp rp) (env.bound b.proc ++ (env.bound b.proc ++ full))
      (joinedSlots s f xs ys) (joinedRows ls f l r) (joinedRows rs f l' r') := by
  have width : (joinedSlots s f xs ys).size = s.size := by simp [joinedSlots,moveArgs_size,restoreArgs_size]
  obtain ⟨_,gate,_⟩ := ParallelReturn.site_calls _ _ _ site
  exact ⟨prior.seen.joined gate site fixed (ready₁ _ rfl).2 (ready₂ _ rfl).2,width.trans prior.width,by simp [width,joinedRows,restoreArgs_size,prior.banks],
    reassign_keys (reassign_keys prior.same left) right,
    (prior.fresh.reassigned (ready₁ _ rfl).1 binds.1.2.2.1).reassigned (ready₂ _ rfl).1 binds.2.2.2.1,
    prior.history.rejoin site⟩

end Vive.Compiler.Optimization.Banks
