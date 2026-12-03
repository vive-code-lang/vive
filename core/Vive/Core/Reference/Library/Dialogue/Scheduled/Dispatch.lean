-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Reader
import Vive.Core.Reference.Interleaving.CallTree.Dispatch
import Vive.Core.Reference.SlotTransfer

/-! Read a fork whose children preserve their public arguments.
    Both contributions to the parent journal follow the
    interleaving chosen by the actual scheduler. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Interleaving.Hosted (Driver)
open Vive.Memory (Interleave)
variable {o : Observe α} {d : Driver σ} {e : Env}

open Interleaving.CallTree (SilentGate)
variable {q : CheckedProc} {end_ : Ending α}

private theorem putBack {s out : Slots} {xs : List Nat} (profile : Prefix (SlotTransfer.actuals s xs) out) :
    restoreArgs (moveArgs s xs) xs out = s := by
  change SlotTransfer.restored s xs out = s
  apply Array.ext (by simp [SlotTransfer.restored,restoreArgs_size,moveArgs_size])
  intro i hi bound
  have h : (SlotTransfer.restored s xs out)[i]? = s[i]? := by
    by_cases used : i ∈ xs
    · obtain ⟨j,pos,at_⟩ := SlotTransfer.received (out := out) used bound
      have lt : j < (SlotTransfer.actuals s xs).size := by simpa using (List.getElem?_eq_some_iff.mp pos).1
      rw [at_ (Nat.lt_of_lt_of_le lt profile.size),profile.get j lt,SlotTransfer.actuals_slot pos bound]
    · exact SlotTransfer.outside used
  simpa [hi,bound] using h

private theorem gathered (e : Env) (s : Cells) (arm : Parallel.Arm) :
    Interleaving.gather (e.slots s) arm = e.slots (s.gather arm.slots) := ((world e).args s _).symm

def Plan.dispatch {gate : Parallel.Site} {left right : CheckedProc} {s : Cells}
    (loc : Parallel.site q pc = .ok gate) (silent : SilentGate o)
    (lp : Machine.findProc p gate.left.name = .ok left) (rp : Machine.findProc p gate.right.name = .ok right)
    (lh : left.decl.nativeLeaf = none) (rh : right.decl.nativeLeaf = none)
    (yes : At o p q gate.both s end_) (no : At o p q gate.unstarted s end_) : At o p q pc s end_ where
  route := .dispatch (.procedure gate.left.name) (.procedure gate.right.name) (s.gather gate.left.slots)
    (s.gather gate.right.slots) yes.route no.route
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
      apply yes.covers next
      unfold Interleaving.CallTree.merge Interleaving.CallTree.save at tail
      simp only [ParallelReturn.joined_slots] at tail
      rw [putBack (s := (site q pc s e).slots) first,putBack (s := (site q pc s e).slots) second] at tail
      exact tail

def dispatch (silent : SilentGate o) (next : Local o p q end_) : Local o p q end_ := fun pc s => do
  match loc : Parallel.site q pc with
  | .error _ => none
  | .ok gate =>
    match lp : Machine.findProc p gate.left.name, rp : Machine.findProc p gate.right.name with
    | .ok left,.ok right =>
      if ordinary : left.decl.nativeLeaf.isNone ∧ right.decl.nativeLeaf.isNone then
        return .dispatch loc silent lp rp (by simpa using ordinary.1) (by simpa using ordinary.2)
          (←next gate.both s) (←next gate.unstarted s)
      none
    | _,_ => none

end Vive.Core.Reference.Library.Dialogue.Scheduled
