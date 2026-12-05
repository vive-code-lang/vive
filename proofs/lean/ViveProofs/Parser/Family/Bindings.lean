-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Source
import ViveProofs.Packages.Enumeration

/-! Exact lookup for the shared parameter environment. Every
    binding in a selected row or a named application identifies
    a corresponding formal and actual at the same position. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Std (HashMap)

def Bindings (names values : List String) (env : HashMap String String) :=
  env.size = names.length ∧ ∀ key v, env[key]? = some v ↔ ∃ i : Nat, names[i]? = some key ∧ values[i]? = some v

theorem bindings (distinct : names.Nodup) (same : values.length = names.length) :
    Bindings names values (HashMap.ofList (names.zip values)) := by
  have keys := List.map_fst_zip (l₁:=names) (l₂:=values) (Nat.le_of_eq same.symm)
  have unique : ((names.zip values).map Prod.fst).Nodup := by rwa [keys]
  constructor
  · rw [HashMap.size_ofList (by simpa [List.Nodup,List.pairwise_map] using unique)]
    simp [same]
  · intro key value
    simp only [Packages.table_iff unique,List.mem_iff_getElem?,List.getElem?_zip_eq_some]

theorem Header.bindings (h : Header scope s f t) (hit : row ∈ f.rows.toList) :
    Bindings f.names.toList row.toList (HashMap.ofList (f.names.toList.zip row.toList)) :=
  Family.bindings h.names.1 (h.width hit)

namespace Declared

theorem Arguments.bindings (h : Arguments params s env t) (distinct : params.toList.Nodup) :
    ∃ values u, Actuals false s values u ∧ values.length = params.size ∧ (token u).text = ")" ∧
      advance u = t ∧ Bindings params.toList values env := by
  obtain ⟨xs,u,cells,width,close,after_,rfl⟩ := h
  exact ⟨xs,u,cells,width,close,after_,Family.bindings distinct width⟩

theorem Document.bindings (h : Document (UseSpec fs kind) path row lineNum out)
    (known : out.family.parameters.toList.Nodup) :
    ∃ ts values u, Scanned path row lineNum ts ∧ Actuals false (start {path,tokens:=ts}) values u ∧
      values.length = out.family.parameters.size ∧ (token u).text = ")" ∧ u.pos+2 = ts.size ∧
      Bindings out.family.parameters.toList values out.bindings := by
  obtain ⟨ts,scan,t,form,last⟩ := h
  obtain ⟨xs,u,cells,len,mark,rfl,bound⟩ := form.2.2.2.2.bindings known
  exact ⟨ts,xs,u,scan,cells,len,mark,last,bound⟩

end Declared

end ViveProofs.Parser.Family
