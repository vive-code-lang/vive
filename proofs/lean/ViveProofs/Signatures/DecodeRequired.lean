-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Required
import ViveProofs.Signatures.Modules

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

open Vive.Core.Result (bind_ok)

private theorem persists (step : Interface → Json → Result Interface)
    (keep : ∀ {m r out}, step m r = .ok out → Validated m row → Validated out row)
    (rows : List Json) (ok : rows.foldlM step m = .ok out) (h : Validated m row) :
    Validated out row := by
  induction rows generalizing m with
  | nil => cases ok; exact h
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,first,rest⟩ := bind_ok ok
    exact ih rest (keep first h)

private theorem valid_rows (rs : List Json) (pass : rs.foldlM Interface.readRequired m = .ok out)
    (member : row ∈ rs) : Validated out row := by
  induction rs generalizing m with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldlM_cons] at pass
    obtain ⟨_,check,rest⟩ := bind_ok pass
    rcases List.mem_cons.mp member with rfl | later
    · exact persists _ (fun h => readRequired_keeps h) _ rest (readRequired_valid check)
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
    rw [← Array.foldlM_toList] at h
    exact persists Interface.readFinalizer (fun h => readFinalizer_keeps h) _ h done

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
