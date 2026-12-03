-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Reader
import Vive.Core.Reference.Interleaving.CallTree.Dispatch
import Vive.Core.Reference.SlotTransfer

/-! Read a fork with checked public writes by its children.
    Both contributions to the parent journal follow the
    interleaving chosen by the actual scheduler. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Interleaving.Hosted (Driver)
open Vive.Memory (Interleave)
variable {o : Observe α} {d : Driver σ} {e : Env}

open Interleaving.CallTree (SilentGate)
variable {q : CheckedProc} {end_ : Ending α}

def Plan.dispatch {gate : Parallel.Site} {left right : CheckedProc} {s : Cells}
    (loc : Parallel.site q pc = .ok gate) (silent : SilentGate o)
    (lp : Machine.findProc p gate.left.name = .ok left) (rp : Machine.findProc p gate.right.name = .ok right)
    (lh : left.decl.nativeLeaf = none) (rh : right.decl.nativeLeaf = none)
    (lw rw_ : Writes) (lg : lw.valid gate.left.slots.length) (rg : rw_.valid gate.right.slots.length)
    (yes : At o p q gate.both (rw_.cells (lw.cells s gate.left) gate.right) end_) (no : At o p q gate.unstarted s end_) : At o p q pc s end_ where
  route := .dispatch (.procedure gate.left.name) (.procedure gate.right.name) (s.gather gate.left.slots)
    (s.gather gate.right.slots) yes.route no.route lw rw_
  covers := by
    intro σ d e post log tag out except given run
    rcases run.dispatched loc lp rp lh rh silent with stopped | ⟨xs,ys,a,b,l,r,merged,zs,rfl,came,other,order,tail⟩
    · exact no.covers given.1 stopped
    · change Eval _ _ _ _ (Machine.frame _ (Interleaving.gather (e.slots s) gate.left)) _ _ _ at came
      change Eval _ _ _ _ (Machine.frame _ (Interleaving.gather (e.slots s) gate.right)) _ _ _ at other
      rw [gathered] at came other
      apply Exception.then_ (given.2 a b l r xs ys merged ⟨_,lp,came⟩ ⟨_,rp,other⟩ order)
      rintro ⟨rfl,rfl,first,second,next⟩
      rw [←gathered] at first second
      refine Exception.map ?_ Then.prior
      let after := rw_.env (lw.env e l) r
      let cells := rw_.cells (lw.cells s gate.left) gate.right
      have cfg : after.policy = e.policy := by simp [after,Writes.policy]
      have live : Eval o d p after.policy (site q gate.both cells after) zs tag out := by
        change Eval _ _ _ _ ⟨q,_,after.slots cells⟩ _ _ _
        rw [cfg,show after.slots cells = _ from Writes.join lg rg first second]
        exact tail
      rw [←cfg]
      apply yes.covers _ live
      rwa [cfg]

def dispatchWith (silent : SilentGate o) (next : Local o p q end_) (lw rw_ : Writes) : Local o p q end_ := fun pc s => do
  match loc : Parallel.site q pc with
  | .error _ => none
  | .ok gate =>
    match lp : Machine.findProc p gate.left.name, rp : Machine.findProc p gate.right.name with
    | .ok left,.ok right =>
      if ordinary : left.decl.nativeLeaf.isNone ∧ right.decl.nativeLeaf.isNone ∧
          lw.valid gate.left.slots.length ∧ rw_.valid gate.right.slots.length then
        return .dispatch loc silent lp rp (by simpa using ordinary.1) (by simpa using ordinary.2.1)
          lw rw_ ordinary.2.2.1 ordinary.2.2.2 (←next gate.both (rw_.cells (lw.cells s gate.left) gate.right)) (←next gate.unstarted s)
      none
    | _,_ => none

abbrev dispatch (silent : SilentGate o) (next : Local o p q end_) := dispatchWith silent next .preserve .preserve

end Vive.Core.Reference.Library.Dialogue.Scheduled
