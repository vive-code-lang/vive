-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Columns
import ViveProofs.Optimization.Naming.Search

/-! The actual per-slot index and binary search pick the last definition inside a basic block. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Earlier (a b : Nat × α) := a.1 ≤ b.1

private theorem from_chunk (p : Nat × Definition) (member : p ∈ chunk code preds effects i pc) : p.1+1 = pc :=
  (inline_before (chunk_iff.mp member).1).1

theorem sorted (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (hi : i < entry.size) :
    ((CFG.index entry code effects preds).writes[i]!).toList.Pairwise Earlier := by
  rw [columns entry code preds effects i hi,List.pairwise_flatMap]
  constructor
  · intro pc _
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk _
    have a := from_chunk _ (List.getElem_mem hj)
    have b := from_chunk _ (List.getElem_mem hk)
    unfold Earlier
    omega
  apply (List.pairwise_lt_range' (s:=1) (n:=code.size-1) 1).imp
  intro k l lt a ha b hb
  have left := from_chunk a ha
  have right := from_chunk b hb
  unfold Earlier
  omega

theorem ordered [Inhabited α] (xs : Array (Nat × α)) (s : xs.toList.Pairwise Earlier) : Ordered xs := by
  intro i j le hi
  by_cases eq : i = j
  · rw [eq]; omega
  have lo : i < xs.size := by omega
  have p := List.pairwise_iff_getElem.mp s i j lo hi (by omega)
  simpa [Earlier,getElem!_def,lo,hi] using p

theorem indexed (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (hi : i < entry.size) :
    let cfg := CFG.index entry code effects preds
    cfg.localWrite? h pc i = cfg.writes[i]!.toList.reverse.find? (within h pc) :=
  latest _ (ordered _ (sorted entry code preds effects hi))

def Last (xs : List (Nat × α)) (h pc : Nat) : Option (Nat × α) → Prop
  | none => ∀ k d, (k,d) ∈ xs → h ≤ k → k < pc → False
  | some (k,d) => (k,d) ∈ xs ∧ h ≤ k ∧ k < pc ∧ ∀ j v, (j,v) ∈ xs → j < pc → j ≤ k

private theorem last {xs : List (Nat × α)} (s : xs.Pairwise Earlier) : Last xs h pc (xs.reverse.find? (within h pc)) := by
  cases result : xs.reverse.find? (within h pc) with
  | none =>
    intro k v mem lo hi
    have no := List.find?_eq_none.mp result (k,v) (List.mem_reverse.mpr mem)
    simp [within,lo,hi] at no
  | some r =>
    obtain ⟨k,v⟩ := r
    obtain ⟨yes,left,right,eq,no⟩ := List.find?_eq_some_iff_append.mp result
    have hit := List.mem_reverse.mp (List.mem_of_find?_eq_some result)
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at yes
    refine ⟨hit,yes.1,yes.2,?_⟩
    intro j d mem upper
    have sorted : (left ++ (k,v)::right).Pairwise (fun u v => Earlier v u) := by
      rw [←eq,List.pairwise_reverse]
      exact s
    have at_ : (j,d) ∈ left ++ (k,v)::right := eq ▸ List.mem_reverse.mpr mem
    rcases List.mem_append.mp at_ with before | after
    · have bad := no _ before
      simp [within,upper] at bad
      omega
    rcases List.mem_cons.mp after with same | tail
    · have := (Prod.mk.inj same).1; omega
    exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ tail

theorem last_write (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (hi : i < entry.size) :
    let cfg := CFG.index entry code effects preds
    Last cfg.writes[i]!.toList head pc (cfg.localWrite? head pc i) := by
  dsimp only
  rw [indexed entry code preds effects hi]
  exact last (sorted entry code preds effects hi)

end ViveProofs.Optimization.Naming
