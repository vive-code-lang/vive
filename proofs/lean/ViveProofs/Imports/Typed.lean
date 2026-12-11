-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.FrameImports
import ViveProofs.Imports.Closure

/-! A physical import is necessary even when the directly named
    module only declares values, if a descendant supplies a frame. -/
namespace ViveProofs.Imports.Typed
open Vive.Surface (ModuleGraph UnitSource ImportDecl)
open Vive.Source.FrameImports (parents valueData keep)
open Vive.Source.Reachable (visit)
open Std (HashMap HashSet)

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
    owner ∈ (parents graph).getD child [] ↔ ∃ u ∈ graph.modules, ImportsUnit owner child u := by
  let test := fun (edges : Vive.Source.Reachable.Imports) => owner ∈ edges.getD child []
  let add := fun (u : UnitSource) (edges : Vive.Source.Reachable.Imports) (dep : ImportDecl) =>
    edges.alter dep.path.text fun xs => some (u.parsed.name.text :: xs.getD [])
  have each (u : UnitSource) edges dep :
      test (add u edges dep) ↔ test edges ∨ (u.parsed.name.text = owner ∧ dep.path.text = child) := by
    unfold test add
    rw [HashMap.getD_alter]
    by_cases eq : dep.path.text = child <;>
      simp [eq,or_comm,eq_comm (b := owner),HashMap.getD_eq_getD_getElem?]
  let link := fun (edges : Vive.Source.Reachable.Imports) (u : UnitSource) => u.parsed.imports.foldl (add u) edges
  have unit (edges) (u : UnitSource) : test (link edges u) ↔ test edges ∨ ImportsUnit owner child u := by
    unfold link ImportsUnit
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
      obtain ⟨u,mem,dep⟩ := (parents_iff ..).mp link
      exact .imported u mem dep ih
  · intro need
    induction need with
    | direct entry => exact ⟨_,HashMap.mem_keys.mpr entry,.here⟩
    | imported u source edge _ ih =>
      obtain ⟨root,mem,path⟩ := ih
      exact ⟨root,mem,path.edge ((parents_iff ..).mpr ⟨u,source,edge⟩)⟩

def DataOnly (u : UnitSource) :=
  ∀ d ∈ u.parsed.declarations, (d.value matches .domain .. | .record .. | .sum ..) = true

theorem data_iff (g : ModuleGraph) (n : String) :
    (valueData g).contains n ↔ (∃ u ∈ g.modules, u.parsed.name.text = n ∧ DataOnly u) ∧ ¬SuppliesFrame g n := by
  let table := visit (parents g) {} g.frames.keys
  let add := fun (seen : HashSet String) (u : UnitSource) =>
    if !g.frames.contains u.parsed.name.text && u.parsed.declarations.all (·.value matches .domain .. | .record .. | .sum ..) &&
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
        have all_ : u.parsed.declarations.all (·.value matches .domain .. | .record .. | .sum ..) ↔ DataOnly u :=
          Array.all_eq_true'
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
  simp only [Vive.Source.frameRoot,HashMap.getD_eq_getD_getElem?,source,Option.getD_some]
  split
  · exact here
  split
  · exact here
  exact Array.mem_filter.mpr ⟨here,retained work row⟩

end ViveProofs.Imports.Typed
