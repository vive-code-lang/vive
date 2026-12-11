-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.FrameImports
import ViveProofs.Imports.Closure

/-! A physical import is necessary even when the directly named
    module only declares values, if a descendant supplies a frame. -/
namespace ViveProofs.Imports.Typed
open Vive.Surface (ModuleGraph UnitSource ImportDecl)
open Vive.Source.FrameImports (parents lexicalData valueData keep)
open Vive.Source.Reachable (visit)
open Std (HashMap HashSet)

open Vive.Surface (ParsedModule)
open Vive.Surface.Frame (primitiveFields? primitiveRecords declaredTypes)

/-- A projected place header keeps its authored order, field types
    and source location. No extra permissions are generated. -/
theorem product_iff (m : ParsedModule) (file : Option String) (h : Vive.Source.Declaration) :
    h ∈ primitiveRecords file m ↔ ∃ d ∈ m.declarations, ∃ fields,
      primitiveFields? (declaredTypes m) d = some fields ∧
      h = {header := ⟨d.name.line, "record" :: d.name.text ::
        fields.toList.map (fun (n,ty) => n.text ++ ":" ++ ty.spelling),file,d.name.column⟩} := by
  unfold primitiveRecords
  rw [Array.mem_filterMap]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  cases shape : primitiveFields? (declaredTypes m) d <;> simp [shape,eq_comm]

private theorem folded (xs : Array α) (step : σ → α → σ) (test : σ → Prop) (add : α → Prop)
    (each : ∀ s x, test (step s x) ↔ test s ∨ add x) (seed : σ) :
    test (xs.foldl step seed) ↔ test seed ∨ ∃ x ∈ xs, add x := by
  rw [←Array.foldl_toList]
  simp only [←Array.mem_toList]
  induction xs.toList generalizing seed with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,each]; simp [or_assoc]

def ImportsUnit (owner child : String) (u : UnitSource) :=
  u.parsed.name.text = owner ∧ ∃ dep ∈ u.parsed.imports, dep.path.text = child

theorem parents_iff (graph : ModuleGraph) (owner child : String) :
    owner ∈ (parents graph).getD child [] ↔
      ∃ u ∈ graph.modules, ¬graph.frames.contains u.parsed.name.text ∧ ImportsUnit owner child u := by
  let test := fun (edges : Vive.Source.Reachable.Imports) => owner ∈ edges.getD child []
  let add := fun (u : UnitSource) (edges : Vive.Source.Reachable.Imports) (dep : ImportDecl) =>
    edges.alter dep.path.text fun xs => some (u.parsed.name.text :: xs.getD [])
  have each (u : UnitSource) edges dep :
      test (add u edges dep) ↔ test edges ∨ (u.parsed.name.text = owner ∧ dep.path.text = child) := by
    unfold test add
    rw [HashMap.getD_alter]
    by_cases eq : dep.path.text = child <;>
      simp [eq,or_comm,eq_comm (b := owner),HashMap.getD_eq_getD_getElem?]
  let link := fun (edges : Vive.Source.Reachable.Imports) (u : UnitSource) =>
    if graph.frames.contains u.parsed.name.text then edges else u.parsed.imports.foldl (add u) edges
  have unit (edges) (u : UnitSource) : test (link edges u) ↔
      test edges ∨ (¬graph.frames.contains u.parsed.name.text ∧ ImportsUnit owner child u) := by
    unfold link ImportsUnit
    by_cases hit : graph.frames.contains u.parsed.name.text
    · simp [hit]
    · simp only [hit,Bool.false_eq_true,↓reduceIte,not_false_eq_true,true_and]
      rw [folded _ _ test _ (each u)]
      by_cases eq : u.parsed.name.text = owner <;> simp [eq]
  change test (graph.modules.foldl link {}) ↔ _
  rw [folded _ _ test _ unit]
  simp [test]

inductive SuppliesFrame (g : ModuleGraph) : String → Prop
  | direct (entry : n ∈ g.frames) : SuppliesFrame g n
  | imported (u : UnitSource) (source : u ∈ g.modules) (edge : ImportsUnit owner child u)
      (target : SuppliesFrame g child) : SuppliesFrame g owner

theorem physical_iff : (visit (parents g) {} g.frames.keys).contains n ↔ SuppliesFrame g n := by
  rw [←HashSet.mem_iff_contains,visit_iff]
  constructor
  · rintro ⟨root,source,path⟩
    induction path with
    | here => exact .direct (HashMap.mem_keys.mp source)
    | edge _ link ih =>
      obtain ⟨u,mem,_,dep⟩ := (parents_iff ..).mp link
      exact .imported u mem dep ih
  · intro need
    induction need with
    | direct entry => exact ⟨_,HashMap.mem_keys.mpr entry,.here⟩
    | imported u source edge _ ih =>
      by_cases hit : g.frames.contains u.parsed.name.text
      · rw [edge.1] at hit
        exact ⟨_,HashMap.mem_keys.mpr (HashMap.mem_iff_contains.mpr hit),.here⟩
      · obtain ⟨root,mem,path⟩ := ih
        exact ⟨root,mem,path.edge ((parents_iff ..).mpr ⟨u,source,hit,edge⟩)⟩

def DataOnly (u : UnitSource) :=
  (∀ d ∈ u.parsed.declarations, (d.value matches .domain .. | .record .. | .sum ..) = true) ∧
  ¬Vive.Surface.Frame.hasPublicProduct u.parsed

theorem data_iff (g : ModuleGraph) (n : String) :
    (valueData g).contains n ↔ (∃ u ∈ g.modules, u.parsed.name.text = n ∧ DataOnly u) ∧ ¬SuppliesFrame g n := by
  let table := visit (parents g) {} g.frames.keys
  let add := fun (seen : HashSet String) (u : UnitSource) =>
    if !g.frames.contains u.parsed.name.text && lexicalData u.parsed &&
        !table.contains u.parsed.name.text then seen.insert u.parsed.name.text else seen
  have each seen u : (add seen u).contains n ↔ seen.contains n ∨
      u.parsed.name.text = n ∧ DataOnly u ∧ ¬SuppliesFrame g n := by
    unfold add
    by_cases same : u.parsed.name.text = n
    · rw [same]
      by_cases needs : SuppliesFrame g n
      · simp [table,physical_iff.mpr needs,needs]
      · have local_ : ¬g.frames.contains n := fun hit => needs (.direct (HashMap.mem_iff_contains.mpr hit))
        have physical : ¬table.contains n := mt physical_iff.mp needs
        have all_ : lexicalData u.parsed ↔ DataOnly u := by
          simp only [lexicalData,DataOnly,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,Array.all_eq_true']
          rfl
        by_cases data : DataOnly u
        · simp [local_,physical,all_.mpr data,data,needs]
        · simp [local_,physical,mt all_.mp data,data,needs]
    · split <;> simp [same,HashSet.contains_insert]
  change (g.modules.foldl add {}).contains n ↔ _
  rw [folded g.modules add (fun (s : HashSet String) => s.contains n = true) _ each {}]
  by_cases need : SuppliesFrame g n <;> simp [need]

theorem retained (work : SuppliesFrame g name) (row : d.words = ["import",name,"as",alias]) :
    keep (valueData g) d := by
  have present : ¬(valueData g).contains name := fun h => (data_iff g name).mp h |>.2 work
  simp [keep,row,present]

/-- Projecting a pending frame preserves any import with a
    physical declaration anywhere along its lexical paths. -/
theorem pending_kept (source : g.frames[g.root]? = some pending)
    (here : d ∈ pending.unit.declarations) (work : SuppliesFrame g name)
    (row : d.words = ["import",name,"as",alias]) :
    d ∈ (Vive.Source.frameRoot g).unit.declarations := by
  have projected : d ∈ (Vive.Surface.Frame.visibleProducts pending g.modules[0]!.parsed).unit.declarations :=
    Array.mem_append.mpr (.inl here)
  simp only [Vive.Source.frameRoot,source]
  split
  · exact projected
  split
  · exact projected
  exact Array.mem_filter.mpr ⟨projected,retained work row⟩

end ViveProofs.Imports.Typed
