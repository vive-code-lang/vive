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
open Frame.DeclarationFamily (DefaultInput DefaultScope Operand Use preceding selectedKey exposeInput)

def exposes (projected : Bool) (k : String) (d : DefaultInput) :=
  d.key == k || (projected && d.captureIndex?.isSome && selectedKey d.key == k)

private theorem expose (s : DefaultScope) (p : Bool) (d : DefaultInput) (k : String) :
    (s.fill f p d).visible[k]? =
      if exposes p k d then some (s.fill f p d).bindings[k]! else s.visible[k]? := by
  cases p <;> cases c : d.captureIndex? <;>
    simp [exposes,DefaultScope.fill,exposeInput,c,HashMap.getElem!_insert,HashMap.getElem?_insert] <;>
    split <;> simp_all

private theorem retained (s : DefaultScope) (d : DefaultInput) (different : d.key ≠ k) :
    (s.fill f p d).bindings[k]! = s.bindings[k]! := by
  cases kind : d.captureIndex? <;> simp [DefaultScope.fill,kind,HashMap.getElem!_insert,different]

/-- After any prefix of defaults, exactly the processed inputs expose
    their new spellings. All other keys keep their original visibility. -/
theorem visible_inputs (s : DefaultScope) (ds : List DefaultInput) (p : Bool) (k : String) :
    let out := ds.foldl (DefaultScope.fill f p) s
    out.visible[k]? = if ds.any (exposes p k) then some out.bindings[k]! else s.visible[k]? := by
  rw [←List.reverse_reverse ds]
  generalize ds.reverse = xs
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.any_append]
    rw [expose]
    by_cases last : exposes p k d
    · simp [last]
    · have diff : d.key ≠ k := by intro eq; simp [exposes,eq] at last
      rw [retained _ d diff]
      simpa [last] using ih

/-- Add the spelling of the selected input to the next default's scope.
    A capture already has a private binding. -/
def assign (s : Frame.Substitution.Bindings × Frame.Substitution.Bindings) (d : DefaultInput) :=
  if d.captureIndex?.isSome then (s.1,s.2.insert d.key s.1[d.key]!) else
    let text := Frame.Substitution.text d.source s.2
    (s.1.insert d.key text,s.2.insert d.key text)

def materialize (f : Frame.DeclarationFamily) (env : Frame.Substitution.Bindings) (ds : List DefaultInput) :=
  let initial := ds.head?.elim env (preceding f env ·.key)
  (ds.foldl assign (env,initial)).1

theorem completion (u : Use) (decl : u.family.statements = false) :
    u.completed.bindings = materialize u.family u.bindings u.omitted := by
  let view := fun s : DefaultScope => (s.bindings,s.visible)
  have same (s : DefaultScope) : u.omitted.foldl assign (view s) =
      view (u.omitted.foldl (DefaultScope.fill u.family false) s) := by
    apply List.foldl_hom view
    intro arg d
    cases kind : d.captureIndex? <;> simp [view,assign,DefaultScope.fill,exposeInput,kind,Lines.marking _ _ _ _ decl]
  exact congrArg Prod.fst (same _).symm

theorem unaffected (h : k ∉ ds.map DefaultInput.key) : (materialize f e ds)[k]? = e[k]? := by
  unfold materialize
  apply List.foldlRecOn (motive := fun s : Frame.Substitution.Bindings × Frame.Substitution.Bindings =>
    s.1[k]? = e[k]?)
  · rfl
  intro s same d mem
  have distinct : d.key ≠ k := fun eq => h (List.mem_map.mpr ⟨d,mem,eq⟩)
  unfold assign
  split
  · exact same
  · simpa [HashMap.getElem?_insert,distinct] using same

/-- Every operand occupies its own formal's position and carries its
    original spelling. Only defaulted syntax is replaced after binding.
    Fragment substitution waits for the private names at expansion. -/
def Initialized (u : Use) (xs : List Operand) :=
  xs.map (·.key) = u.family.names.toList ∧
  ∃ env, Bindings u.family.names.toList (xs.map Operand.text) env ∧
    u.bindings = if u.family.statements then env else materialize u.family env u.omitted

theorem Initialized.lookup (h : Initialized u xs) (explicit : k ∉ u.omitted.map DefaultInput.key) :
    u.bindings[k]? = some v ↔ ∃ i : Nat, u.family.names[i]? = some k ∧ (xs.map Operand.text)[i]? = some v := by
  obtain ⟨_,env,exact_,result⟩ := h
  rw [result]
  split
  · simpa using exact_.2 k v
  · rw [unaffected explicit]
    simpa using exact_.2 k v

theorem Arguments.bindings (h : Arguments source s out t) (known : out.family.names.toList.Nodup) :
    ∃ xs, Supplied source out.family.parameters s xs t ∧ Initialized out xs := by
  obtain ⟨xs,chosen,eq,_⟩ := h
  refine ⟨xs,chosen,?_⟩
  obtain ⟨_,cells,_⟩ := chosen
  have keys : xs.map (·.key) = out.family.names.toList := by
    simpa [Frame.DeclarationFamily.names] using cells.keys
  have lookup := Family.bindings known (values := xs.map Operand.text)
    (by simpa using congrArg List.length keys)
  refine ⟨keys,_,lookup,?_⟩
  rw [eq,bound_parts]
  let raw := initial out.name out.family xs source
  cases h : out.family.statements
  · have decl : raw.family.statements = false := h
    simpa [Use.completed,raw,initial,h,←keys,List.zip_map'] using completion raw decl
  · simp [h,initial,←keys,List.zip_map']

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
