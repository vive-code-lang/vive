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
    let env := Frame.Substitution.environment f.names row
    env.size = (f.names.toList.filter (· != "_")).length ∧
      ∀ key v, env[key]? = some v ↔ key ≠ "_" ∧
        ∃ i : Nat, f.names[i]? = some key ∧ row[i]? = some v := by
  have keys : (Frame.Substitution.columns f.names row).map Prod.fst =
      f.names.toList.filter (· != "_") := by
    have width := h.width hit
    have eq := List.map_fst_zip (l₁:=f.names.toList) (l₂:=row.toList) (by simp [width])
    conv => rhs; rw [← eq, List.filter_map]
    rfl
  have unique : ((Frame.Substitution.columns f.names row).map Prod.fst).Nodup := by
    rw [keys]
    exact h.names.1
  dsimp only [Frame.Substitution.environment]
  constructor
  · rw [HashMap.size_ofList (by simpa [List.Nodup,List.pairwise_map] using unique),←keys,List.length_map]
  · intro key value
    rw [Packages.table_iff unique,Frame.Substitution.columns,List.mem_filter]
    simp [List.mem_iff_getElem?,List.getElem?_zip_eq_some,and_comm]

namespace Declared

theorem Arguments.bindings (h : Arguments source s out t) (known : out.family.names.toList.Nodup) :
    ∃ xs, Supplied source out.family.parameters s xs t ∧ Bindings out.family.names.toList (xs.map (·.text)) out.bindings := by
  obtain ⟨xs,chosen,eq⟩ := h
  refine ⟨xs,chosen,?_⟩
  have lookup := congrArg Frame.DeclarationFamily.Use.bindings eq
  rw [lookup]
  obtain ⟨_,cells,_⟩ := chosen
  exact Family.bindings known (by simpa [Frame.DeclarationFamily.names] using cells.length)

theorem Document.bindings (h : Document (Application source fs kind) path row lineNum out)
    (known : out.family.names.toList.Nodup) :
    ∃ ts name u xs t, Scanned path row lineNum ts ∧
      Path (advance {path,tokens:=ts}) name u ∧ name.text = out.name ∧
      Supplied source out.family.parameters u xs t ∧
      t.pos+1 = ts.size ∧ Bindings out.family.names.toList (xs.map (·.text)) out.bindings := by
  obtain ⟨ts,scan,t,⟨_,name,u,token_,key,_,_,args⟩,last⟩ := h
  obtain ⟨xs,chosen,bound⟩ := args.bindings known
  exact ⟨ts,name,u,xs,t,scan,token_,key,chosen,last,bound⟩

end Declared

end ViveProofs.Parser.Family
