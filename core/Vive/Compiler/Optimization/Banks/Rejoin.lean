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
  reassign (reassign banks f.left.slots left) f.right.slots right

theorem Visits.rejoin (h : Visits env c pc full) (site : Parallel.site c pc = .ok f) (lp rp : Bool) :
    Visits env c (f.continuation lp rp) (env.bound c ++ (env.bound c ++ full)) := by
  obtain ⟨_,gate,⟨_,first⟩,⟨_,yes,no⟩⟩ := ParallelReturn.site_calls _ _ _ site
  have left := (h.next gate (.head _)).resumed first lp
  cases lp
  · exact left.resumed no rp
  · exact left.resumed yes rp

theorem Past.rejoin (h : Past policy c pc s) (site : Parallel.site c pc = .ok f) :
    Past policy c (f.continuation lp rp) (joinedSlots s f xs ys) := by
  refine Interleaving.replayJoin (trace := Past policy c) site ?_ ?_ ?_
  · intro _ _ gate
    exact h.step (.scheduled gate .gate)
  all_goals intro _ _ _ _ _ call prior _; exact prior.step (.call call _ _)

theorem Match.rejoin (prior : Match env policy a.proc b.proc pc full s ls rs)
    (site : Parallel.site b.proc pc = .ok f) (binds : Arms env b.proc full f)
    (left : keys l = keys l') (right : keys r = keys r')
    (ready₁ : Fulfilled (some (env.mark f.left.name)) l) (ready₂ : Fulfilled (some (env.mark f.right.name)) r) :
    Match env policy a.proc b.proc (f.continuation lp rp) (env.bound b.proc ++ (env.bound b.proc ++ full))
      (joinedSlots s f xs ys) (joinedRows ls f l r) (joinedRows rs f l' r') := by
  have width : (joinedSlots s f xs ys).size = s.size := by simp [joinedSlots,moveArgs_size,restoreArgs_size]
  exact ⟨prior.seen.rejoin site lp rp,width.trans prior.width,by simp [width,joinedRows,reassign_size,prior.banks],
    reassign_keys (reassign_keys prior.same left) right,
    (prior.fresh.reassigned (ready₁ _ rfl) binds.1.2.2).reassigned (ready₂ _ rfl) binds.2.2.2,
    prior.history.rejoin site⟩

end Vive.Compiler.Optimization.Banks
