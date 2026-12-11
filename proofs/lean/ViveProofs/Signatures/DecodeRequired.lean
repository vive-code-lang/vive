-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.Signatures.Required
import ViveProofs.Signatures.Modules

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

open Vive.Core.Result (bind_ok foldlM_inv foldlM_array_inv)

private theorem valid_rows (rs : List Json) (pass : rs.foldlM Interface.readRequired m = .ok out)
    (member : row ∈ rs) : Validated out row := by
  induction rs generalizing m with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldlM_cons] at pass
    obtain ⟨_,check,rest⟩ := bind_ok pass
    rcases List.mem_cons.mp member with rfl | later
    · exact foldlM_inv rest (fun m => Validated m row) (readRequired_valid check) fun _ _ _ _ prev ok =>
        readRequired_keeps ok prev
    · exact ih rest later

/-- All required bodies were successfully parsed and checked. Every map
    entry points to the definition recovered from the supplied source text. -/
theorem required_definitions (h : Interface.fromApi api = .ok m)
    (req : api.getObjVal? "sourceSchemes" = .ok field) :
    ∃ rows, field = .arr rows ∧ ∀ row ∈ rows, Validated m row := by
  unfold Interface.fromApi at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  simp only [req] at h
  obtain ⟨rows,read,h⟩ := bind_ok h
  have arr : field = .arr rows := by
    cases field <;> try contradiction
    cases read; rfl
  obtain ⟨after,loaded,h⟩ := bind_ok h
  refine ⟨rows,arr,?_⟩
  intro row hr
  rw [← Array.foldlM_toList] at loaded
  have done := valid_rows _ loaded (Array.mem_toList_iff.mpr hr)
  cases final : api.getObjValAs? (Array Json) "privateFinalizers" with
  | error e => simp [final] at h; cases h; exact done
  | ok rs =>
    simp only [final, pure_bind, bind_pure] at h
    exact foldlM_array_inv h (fun m => Validated m row) done fun _ _ _ _ prev ok => readFinalizer_keeps ok prev

/-- Invalid required text, header, name, origin or inferred requirements
    invalidates the entire query before filtering by package or member. -/
theorem malformed_required (pairs : jsonPairs logical = .ok entries) (module_ : (key,api) ∈ entries)
    (req : api.getObjVal? "sourceSchemes" = .ok (.arr rows)) (mem : row ∈ rows)
    (bad : ¬ ∃ path moduleName decl scheme, Definition path moduleName key row decl scheme)
    (identity : String) (entry : Option String) :
    ∃ e, callableSignatures identity logical entry = .error e := by
  apply malformed pairs module_ _ identity entry
  rintro ⟨m,ok,rfl⟩
  obtain ⟨_,eq,all⟩ := required_definitions ok req
  cases eq
  obtain ⟨d,s,checked,_⟩ := all _ mem
  exact bad ⟨_,_,d,s,checked⟩

end ViveProofs.Signatures
