-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import ViveProofs.Effects.Generation.Rows
import ViveProofs.Effects.Spawn

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- A replacement binds the selected instance only at its request site. -/
def replace (targets : SiteMap String) (k : Sites.Key) (v : Var × Option CallTarget) : Var × Option CallTarget :=
  (v.1,match targets[k]? with | some name => some (.procedure name) | none => v.2)

theorem specialize_site (row : Inferred) (ts targets) (k : Sites.Key) :
    (row.specialize ts targets).exprs[k]? = row.exprs[k]?.map (replace targets k) :=
  Sites.rebuild row.exprs (replace targets) k

theorem specialize_calls (row : Inferred) (ts targets) (name : String) :
    name ∈ (row.specialize ts targets).calls ↔
      (name ∈ row.calls ∧ name ∉ ts) ∨ ∃ k : Sites.Key, targets[k]? = some name := by
  have put (cs : Array String) (v : Sites.Key × String) :
      name ∈ (if cs.contains v.2 then cs else cs.push v.2) ↔ name ∈ cs ∨ v.2 = name := by
    split <;> simp_all [eq_comm]
  unfold Inferred.specialize
  simp only
  rw [Std.HashMap.fold_eq_foldl_toList]
  rw [accumulates _ (name ∈ ·) (fun v => v.2 = name) put]
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,Std.HashMap.mem_iff_contains]

def Filled (row : Inferred) (ts : Std.HashMap String NumericTemplate) (targets : SiteMap String) :=
  ∀ (k : Sites.Key) v n, row.exprs[k]? = some (v,some (.procedure n)) → n ∈ ts → targets[k]? ≠ none

theorem specialize_covered (before : RowCovered row) (done_ : Filled row ts targets) :
    RowCovered (row.specialize ts targets) := by
  intro k v n hit
  rw [specialize_site] at hit
  rw [specialize_calls]
  cases site : row.exprs[k]? with
  | none => simp [site] at hit
  | some pair =>
    obtain ⟨u,t⟩ := pair
    cases req : targets[k]? with
    | some name =>
      have nameEq : name = n := by
        simp [site,req,replace] at hit
        exact hit.2
      exact .inr ⟨k,nameEq ▸ req⟩
    | none =>
      have entry : row.exprs[k]? = some (v,some (.procedure n)) := by simpa [site,req,replace] using hit
      refine .inl ⟨before _ _ _ entry,fun mem => ?_⟩
      exact done_ _ _ _ entry mem req

end ViveProofs.Effects.Generation
