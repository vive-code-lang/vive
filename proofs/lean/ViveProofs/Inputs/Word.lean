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
    Ready p (retainWords xs op) i ↔ Ready p xs i ∧ Kind.word.permits p i op := by
  unfold retainWords
  split
  · rename_i name ts args w yes no
    rw [call,actual]
    simp [Kind.permits]
  · rename_i op yes no other
    rw [Kind.permits.eq_3]
    · simp only [primitiveKeeps_eq]
      cases clobbers true op with
      | none => simp [Ready]
      | some ds => simp [drop]
    · assumption
  · rw [Kind.permits.eq_4] <;> first | assumption | simp

private theorem step (xs : WordSlots) (op : Instr) :
    Ready p (wordStep xs op) i ↔
      (Ready p xs i ∧ addressed? op ≠ some i) ∧ Kind.word.permits p i op := by
  unfold wordStep
  cases addressed? op <;> simp [disabled,retained,eq_comm,and_comm,and_left_comm,and_assoc]

private theorem process (xs : WordSlots) (code : List Instr) :
    Ready p (code.foldl wordStep xs) i ↔
      (Ready p xs i ∧ AddressFree code i) ∧ ∀ ins ∈ code, Kind.word.permits p i ins := by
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

private def finish (xs : WordSlots) := xs.toList.zipIdx.filterMap fun (needs,i) => needs.map (i,·)

private theorem listed (xs : WordSlots) : Offers (finish xs) p i ↔ Ready p xs i := by
  unfold Offers finish Ready
  simp [List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,Option.map_eq_some]

theorem offers (q : CheckedProc) : Offers (wordRules q) p i ↔ Kind.word.accepts q p i := by
  change Offers (if (ScalarInputs.initial q).all Option.isNone then [] else
    finish (q.code.foldl wordStep (ScalarInputs.initial q))) p i ↔ _
  rw [Kind.accepts,←initial]
  split
  · rename_i no
    simp [Offers,empty no]
  · rw [listed,←Array.foldl_toList,process]

end ViveProofs.Inputs.Word
