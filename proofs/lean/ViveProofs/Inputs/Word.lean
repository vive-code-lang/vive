-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Actuals

/-! A word's rule collects all matching call arguments. A primitive
    must leave the slot outside its write set or establish disjointness. -/
namespace ViveProofs.Inputs.Word
open Vive.Core ScalarInputs

private theorem actual (args : List Nat) :
    (∀ a ∈ args.zipIdx, Send p i name w a) ↔ ∀ j, args[j]? = some i → p (name,j) ∧ w j = false := by
  refine ⟨fun h j m => h (i,j) (List.mk_mem_zipIdx_iff_getElem?.mpr m) rfl,?_⟩
  rintro h ⟨a,j⟩ m eq
  change a = i at eq
  cases eq
  exact h j (List.mk_mem_zipIdx_iff_getElem?.mp m)

private theorem retained (xs : WordSlots) (op : Instr) :
    Ready p (retainWords d xs op) i ↔ Ready p xs i ∧ Kind.word.permits d p i op := by
  unfold retainWords retain
  split
  · rename_i name ts args w yes no
    rw [call,actual]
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

private theorem step (xs : WordSlots) (op : Instr) :
    Ready p (wordStep d xs op) i ↔
      (Ready p xs i ∧ addressed? op ≠ some i) ∧ Kind.word.permits d p i op := by
  unfold wordStep
  cases addressed? op <;> simp [disabled,retained,eq_comm,and_comm,and_left_comm,and_assoc]

private theorem process (xs : WordSlots) (code : List Instr) :
    Ready p (code.foldl (wordStep d) xs) i ↔
      (Ready p xs i ∧ AddressFree code i) ∧ ∀ ins ∈ code, Kind.word.permits d p i ins := by
  unfold AddressFree
  induction code generalizing xs with
  | nil => simp
  | cons ins rest ih =>
    simp only [List.foldl_cons,ih,step,List.forall_mem_cons,and_comm,and_left_comm,and_assoc]

private theorem empty {xs : WordSlots} (no : xs.all Option.isNone) : ¬Ready p xs i := by
  rintro ⟨vs,hit,_⟩
  have m := List.mem_of_getElem? (show xs.toList[i]? = some (some vs) by simpa using hit)
  rw [←Array.all_toList,List.all_eq_true] at no
  cases no _ m

private theorem listed (xs : WordSlots) : Offers (Vive.Analysis.Indexed.entries xs id) p i ↔ Ready p xs i := by
  unfold Offers Ready
  simp only [Vive.Analysis.Indexed.mem_entries,id_eq,exists_eq_right]

theorem offers (q : CheckedProc) : Offers (wordRules q) p i ↔ Kind.word.accepts q p i := by
  change Offers (if (ScalarInputs.initial q).all Option.isNone then [] else
    Vive.Analysis.Indexed.entries (q.code.foldl (wordStep q.decl) (ScalarInputs.initial q)) id) p i ↔ _
  rw [Kind.accepts,←initial]
  split
  · rename_i no
    simp [Offers,empty no]
  · rw [listed,←Array.foldl_toList,process]

end ViveProofs.Inputs.Word
