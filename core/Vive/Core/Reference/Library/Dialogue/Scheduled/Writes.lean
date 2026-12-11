-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reply
import Vive.Core.Reference.Interleaving.CallTree.Dispatch
import Vive.Core.Range.Restoration

/-! Restore the checked public writes of each child after
    a fork. Disjoint captures let the second child use
    its original operands after the first result is bound. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

inductive Writes where
  | preserve
  | bind (row : Layout)
  deriving DecidableEq

def Writes.valid (mode : Writes) (n : Nat) := match mode with
  | .preserve => true
  | .bind row => decide (row.size = n)

def Writes.holds (mode : Writes) (args out : Slots) := match mode with
  | .preserve => Prefix args out
  | .bind row => row.holds args out

def Writes.cells (mode : Writes) (caller : Cells) (arm : Parallel.Arm) := match mode with
  | .preserve => caller
  | .bind row => row.restore caller arm.slots

def Writes.env (mode : Writes) (e : Env) (slots : Slots) := match mode with
  | .preserve => e
  | .bind _ => e.bind slots e.mem

theorem Writes.policy (mode : Writes) (e : Env) : (mode.env e out).policy = e.policy := by cases mode <;> rfl

theorem putBack {s out : Slots} {xs : List Nat} (profile : Prefix (gatherArgs s xs) out) :
    restoreArgs (moveArgs s xs) xs out = s := by
  rw [Range.restore_moved]
  apply Range.restore_eq rfl (fun _ _ _ => rfl)
  intro i j inside ⟨pos,_⟩
  have room : j < (gatherArgs s xs).size := by simpa using (List.getElem?_eq_some_iff.mp pos).1
  rw [profile.read j room,gatherArgs_value s xs pos,getElem!_pos s i inside,getElem?_pos s i inside]

theorem gathered (e : Env) (s : Cells) (arm : Parallel.Arm) :
    Interleaving.gather (e.slots s) arm = e.slots (s.gather arm.slots) := ((world e).args s _).symm


variable {first second : Writes} {e : Env} {gate : Parallel.Site} {s : Cells} {arm : Parallel.Arm}

private theorem restore (ok : first.valid arm.slots.length) (seen : first.holds (Interleaving.gather (e.slots s) arm) out) :
    (first.env e out).slots (first.cells s arm) = restoreArgs (moveArgs (e.slots s) arm.slots) arm.slots out := by
  cases first
  · exact (putBack seen).symm
  · rw [gathered] at seen
    exact Layout.restored (of_decide_eq_true ok) seen

theorem Writes.join (left : first.valid gate.left.slots.length) (right : second.valid gate.right.slots.length)
    (l : first.holds (Interleaving.gather (e.slots s) gate.left) xs)
    (r : second.holds (Interleaving.gather (e.slots s) gate.right) ys) :
    (second.env (first.env e xs) ys).slots (second.cells (first.cells s gate.left) gate.right) =
      restoreArgs (restoreArgs (moveArgs (e.slots s) (gate.left.slots ++ gate.right.slots)) gate.left.slots xs) gate.right.slots ys := by
  have keeps : second.holds (Interleaving.gather ((first.env e xs).slots (first.cells s gate.left)) gate.right) ys := by
    rw [restore left l,Interleaving.gather_right]
    exact r
  rw [restore right keeps,restore left l,ParallelReturn.joined_slots]

end Vive.Core.Reference.Library.Dialogue.Scheduled
