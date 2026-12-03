-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reply
import Vive.Core.Reference.Interleaving.CallTree.Dispatch
import Vive.Core.Reference.SlotTransfer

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
