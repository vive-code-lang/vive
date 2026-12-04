-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Index

/-! The column for each slot lists all indexed definitions in instruction order. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def emitted (k i : Nat) (ws : List (Nat × Definition)) :=
  ws.filterMap (fun (j,d) => if j = i then some (k,d) else none)

def chunk (code : Array Vive.Core.Instr) (preds : Preds) (effects : Array SiteEffects) (i pc : Nat) :=
  (inlineBefore code preds pc).elim [] (fun k => emitted k i effects[k]!.success)

theorem emitted_iff {ws : List (Nat × Definition)} : (j,d) ∈ emitted k i ws ↔ j = k ∧ (i,d) ∈ ws := by
  simp only [emitted,List.mem_filterMap]
  constructor
  · rintro ⟨⟨n,v⟩,mem,eq⟩
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i yes
    subst n
    cases eq
    exact ⟨rfl,mem⟩
  rintro ⟨rfl,mem⟩
  exact ⟨(i,d),mem,by simp⟩

theorem chunk_iff : (k,d) ∈ chunk code preds effects i pc ↔ inlineBefore code preds pc = some k ∧ (i,d) ∈ effects[k]!.success := by
  unfold chunk
  cases inlineBefore code preds pc <;> simp [emitted_iff,eq_comm]
  intro h
  subst k
  rfl

private theorem extend_width (ws : List (Nat × Definition)) (cols : Columns) :
    (extend k ws cols).size = cols.size := by
  induction ws generalizing cols with
  | nil => rfl
  | cons item tail ih =>
    change (extend _ _ (appendWrite ..)).size = _
    rw [ih]; simp [appendWrite]

private theorem extend_places (ws : List (Nat × Definition)) (cols : Columns) (hi : i < cols.size) :
    (extend k ws cols)[i]!.toList = cols[i]!.toList ++ emitted k i ws := by
  induction ws generalizing cols with
  | nil => simp [extend,emitted]
  | cons pair rest ih =>
    obtain ⟨j,v⟩ := pair
    change (extend _ rest (appendWrite k cols (j,v)))[i]!.toList = _
    rw [ih _ (by simpa [appendWrite] using hi)]
    by_cases eq : j = i <;> simp [appendWrite,emitted,getElem!_def,Array.getElem_modify,hi,eq]

theorem grow_width (s : Group) : (grow code preds effects s pc).2.size = s.2.size := by
  unfold grow
  split <;> first | rfl | exact extend_width _ _

private theorem grow_places (s : Group) (hi : i < s.2.size) :
    (grow code preds effects s pc).2[i]!.toList = s.2[i]!.toList ++ chunk code preds effects i pc := by
  unfold grow chunk
  cases inlineBefore code preds pc <;> first | exact extend_places _ _ hi | simp

private theorem all_places (xs : List Nat) (s : Group) (hi : i < s.2.size) :
    (xs.foldl (grow code preds effects) s).2[i]!.toList = s.2[i]!.toList ++ xs.flatMap (chunk code preds effects i) := by
  induction xs generalizing s with
  | nil => simp
  | cons pc xs ih =>
    rw [List.foldl_cons,ih _ (by simpa [grow_width] using hi),grow_places _ hi,List.flatMap_cons,List.append_assoc]

theorem columns (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (i : Nat) (hi : i < entry.size) :
    (CFG.index entry code effects preds).writes[i]!.toList = (positions code.size).flatMap (chunk code preds effects i) := by
  have eq := congrArg MProd.snd (index_eq entry code effects preds)
  change (CFG.index entry code effects preds).writes = _ at eq
  rw [eq,all_places _ _ (by simpa [init] using hi)]
  simp [init,hi,getElem!_def,Array.getElem?_replicate]

theorem position_iff : k ∈ positions n ↔ 0 < k ∧ k < n := by
  simp only [positions,List.mem_range']
  constructor
  · rintro ⟨i,h,rfl⟩; omega
  rintro ⟨lt,hi⟩
  exact ⟨k-1,by omega,by omega⟩

theorem column_iff (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (hi : i < entry.size) :
    (k,v) ∈ (CFG.index entry code effects preds).writes[i]!.toList ↔
      k+1 < code.size ∧ inlineBefore code preds (k+1) = some k ∧ (i,v) ∈ effects[k]!.success := by
  rw [columns entry code preds effects i hi,List.mem_flatMap]
  simp only [chunk_iff,position_iff]
  constructor
  · rintro ⟨pc,⟨_,bound⟩,before,mem⟩
    cases (inline_before before).1
    exact ⟨bound,before,mem⟩
  rintro ⟨bound,before,mem⟩
  exact ⟨k+1,⟨by omega,bound⟩,before,mem⟩

end ViveProofs.Optimization.Naming
