-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Source
import ViveProofs.Parser.Family.Lines.Defaults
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
  rw [show Frame.Substitution.environment f.names row = HashMap.ofList (Frame.Substitution.columns f.names row) from rfl]
  constructor
  · rw [HashMap.size_ofList (by simpa [List.Nodup,List.pairwise_map] using unique),←keys,List.length_map]
  · intro key value
    rw [Packages.table_iff unique,Frame.Substitution.columns,List.mem_filter]
    simp [List.mem_iff_getElem?,List.getElem?_zip_eq_some,and_comm]

namespace Declared
open Frame.DeclarationFamily (Operand Use preceding scopedArguments)

/-- A declaration family's defaults follow their textual order.
    A statement fragment also sees preceding private place bindings. -/
def materialize (f : Frame.DeclarationFamily) (env : Frame.Substitution.Bindings) (ds : List (String × String)) :=
  ds.foldl (fun e (key,src) => e.insert key (Frame.Substitution.text src (preceding f e key))) env

theorem completion (u : Use) (decl : u.family.statements = false) :
    (scopedArguments u).1 = materialize u.family u.bindings u.omitted := by
  unfold materialize scopedArguments
  symm
  apply List.foldl_hom Prod.fst (init := (u.bindings,u.keys))
  rintro ⟨env,keys⟩ ⟨name,src⟩
  dsimp only
  rw [Lines.marking _ _ _ _ decl]

theorem unaffected (h : k ∉ ds.map Prod.fst) : (materialize f e ds)[k]? = e[k]? := by
  induction ds generalizing e with
  | nil => rfl
  | cons arg rest ih =>
    rcases arg with ⟨name,src⟩
    simp only [List.map_cons,List.mem_cons,not_or] at h
    change (materialize f _ rest)[k]? = _
    rw [ih h.2,HashMap.getElem?_insert]
    simp [Ne.symm h.1]

/-- Every operand occupies its own formal's position and carries its
    original spelling. Only defaulted syntax is replaced after binding.
    Fragment substitution waits for the private names at expansion. -/
def Initialized (u : Use) (xs : List Operand) :=
  xs.map (·.key) = u.family.names.toList ∧
  ∃ env, Bindings u.family.names.toList (xs.map Operand.text) env ∧
    u.bindings = if u.family.statements then env else materialize u.family env u.omitted

theorem Initialized.lookup (h : Initialized u xs) (explicit : k ∉ u.omitted.map Prod.fst) :
    u.bindings[k]? = some v ↔ ∃ i : Nat, u.family.names[i]? = some k ∧ (xs.map Operand.text)[i]? = some v := by
  obtain ⟨_,env,exact_,result⟩ := h
  rw [result]
  split
  · simpa using exact_.2 k v
  · rw [unaffected explicit]
    simpa using exact_.2 k v

theorem Arguments.bindings (h : Arguments source s out t) (known : out.family.names.toList.Nodup) :
    ∃ xs, Supplied source out.family.parameters s xs t ∧ Initialized out xs := by
  obtain ⟨xs,chosen,eq⟩ := h
  refine ⟨xs,chosen,?_⟩
  obtain ⟨_,cells,_⟩ := chosen
  have keys : xs.map (·.key) = out.family.names.toList := by
    simpa [Frame.DeclarationFamily.names] using cells.keys
  have lookup := Family.bindings known (values := xs.map Operand.text)
    (by simpa using congrArg List.length keys)
  refine ⟨keys,_,lookup,?_⟩
  rw [eq]
  simp only [Frame.DeclarationFamily.bound,←keys,List.zip_map']
  split
  · rfl
  · rename_i decl
    rw [completion _ (by simpa using decl)]

theorem Document.bindings (h : Document (Application source fs kind) path row lineNum out)
    (known : out.family.names.toList.Nodup) :
    ∃ ts name u xs t, Scanned path row lineNum ts ∧
      Path (advance {path,tokens:=ts}) name u ∧ (Frame.DeclarationFamily.target source name).text = out.name ∧
      Supplied source out.family.parameters u xs t ∧
      t.pos+1 = ts.size ∧ Initialized out xs := by
  obtain ⟨ts,scan,t,⟨_,name,u,token_,key,_,_,args⟩,last⟩ := h
  obtain ⟨xs,chosen,bound⟩ := args.bindings known
  exact ⟨ts,name,u,xs,t,scan,token_,key,chosen,last,bound⟩

end Declared

end ViveProofs.Parser.Family
