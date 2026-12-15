-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Bodies

/-! A word's rule collects all matching call arguments. A primitive
    must leave the slot outside its write set or establish disjointness. -/
namespace ViveProofs.Inputs.Word
open Vive.Core ScalarInputs

open FormalPlan (clearWritten)
open FormalPlan.Rows (Ready drop disabled)

private theorem initial (q : CheckedProc) :
    Ready p (ScalarInputs.initial q) i ∧ AddressFree q.code.toList i ↔ Kind.word.initial q i := by
  unfold Ready ScalarInputs.initial Kind.initial Kind.eligible
  simp only [withAllowedSlots_eq,Array.getElem?_mapIdx,List.getElem?_toArray]
  cases q.decl.args[i]? <;> simp [and_left_comm,and_assoc,and_comm]

private theorem retained (xs : FormalPlan.Rows) (op : Instr) :
    Ready p (retainWords d xs op) i ↔ Ready p xs i ∧ Kind.word.permits d p i op := by
  unfold retainWords retain
  split
  · rename_i name ts args w yes no
    rw [FormalPlan.Rows.forwarded]
    simp [Kind.permits]
  · rename_i cmd y n
    by_cases held : bankKeeps d cmd i <;> simp [Kind.permits,formalKeeps,Ready,held]
  · rename_i op yes no call_ other
    rw [Kind.permits.eq_3]
    · simp only [formalKeeps,other,primitiveKeeps_eq]
      cases clobbers true op with
      | none => simp [Ready]
      | some ds => simp [clearWritten,drop]
    · assumption
  · rw [Kind.permits.eq_4] <;> first | assumption | simp

private theorem step (xs : FormalPlan.Rows) (op : Instr) :
    Ready p (wordStep d xs op) i ↔
      Ready p xs i ∧ (addressed? op ≠ some i ∧ Kind.word.permits d p i op) := by
  unfold wordStep
  cases addressed? op <;> simp [disabled,retained,eq_comm,and_comm,and_left_comm,and_assoc]

private theorem empty {xs : FormalPlan.Rows} (no : xs.all Option.isNone) : ¬Ready p xs i := by
  rintro ⟨vs,hit,_⟩
  have m := List.mem_of_getElem? (show xs.toList[i]? = some (some vs) by simpa using hit)
  rw [←Array.all_toList,List.all_eq_true] at no
  cases no _ m

theorem offers (q : CheckedProc) : Offers (wordRules q) p i ↔ Kind.word.accepts q p i := by
  change Offers (if (ScalarInputs.initial q).all Option.isNone then [] else
    Vive.Analysis.Indexed.entries (q.code.foldl (wordStep q.decl) (ScalarInputs.initial q)) id) p i ↔ _
  rw [Kind.accepts,←initial (p := p)]
  split
  · rename_i no
    simp [Offers,empty no]
  · unfold Offers Contains
    rw [FormalPlan.Rows.listed,←Array.foldl_toList,FormalPlan.Rows.process (wordStep q.decl)
      (fun op => addressed? op ≠ some i ∧ Kind.word.permits q.decl p i op) step]
    simp only [AddressFree,forall_and,and_assoc]

end ViveProofs.Inputs.Word
