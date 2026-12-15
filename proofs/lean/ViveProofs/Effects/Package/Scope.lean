-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest
import Vive.Core.Result.Lists

/-! An image may carry a transitive dependency. A source import can name
    it only through an explicit manifest key or a selected SDK module. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

theorem aliases_exact (deps : List (String × String)) (name key : String) :
    name ∈ (dependencyAliases deps).getD key [] ↔ (name,key) ∈ deps := by
  simpa [dependencyAliases, HashMap.getD_eq_getD_getElem?, Vive.Analysis.groupRows,
    List.foldr_reverse, Prod.exists, and_comm, and_left_comm, and_assoc] using
    Vive.Analysis.groupRows_mem deps.reverse Prod.swap key name

private theorem installed (labels : List String) (prior : HashMap String String)
    (name origin : String) :
    (labels.foldl (fun tab n => tab.insert n origin) prior)[name]? =
      if name ∈ labels then some origin else prior[name]? := by
  induction labels generalizing prior with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih,HashMap.getElem?_insert]
    by_cases mem : name ∈ ns <;> simp [mem,eq_comm (a := n)]

def Direct (deps : List (String × String)) (m : Interface) (name : String) : Prop :=
  (name,m.origin) ∈ deps ∨ ∃ alias, (alias,m.package) ∈ deps ∧ m.under alias = name

theorem import_selected (s : Scope) (deps : List (String × String)) (m : Interface) :
    (s.importModule (dependencyAliases deps) m).names[name]? = some key ↔
      (Direct deps m name ∧ m.origin = key) ∨ (¬Direct deps m name ∧ s.names[name]? = some key) := by
  unfold Scope.importModule
  rw [installed]
  have direct : name ∈ ((dependencyAliases deps).getD m.package []).map m.under ++
      (dependencyAliases deps).getD m.origin [] ↔ Direct deps m name := by
    simp only [List.mem_append,List.mem_map,aliases_exact,Direct,or_comm]
  split <;> rename_i yes
  · simp [direct.mp yes]
  · simp [mt direct.mpr yes]

private theorem imported_inv (run : importedScope external deps = .ok s) (P : Scope → Prop) (empty_ : P {})
    (add : ∀ j ∈ external, ∀ prev m, P prev → Interface.fromApi j = .ok m →
      P (prev.importModule (dependencyAliases deps) m)) : P s := by
  refine Vive.Core.Result.foldlM_inv run P empty_ ?_
  intro j mem prev out ok read
  obtain ⟨m,decoded,step⟩ := Vive.Core.Result.bind_ok read
  cases step
  exact add j mem prev m ok decoded

theorem imported_only (run : importedScope external deps = .ok s) (hit : s.names[name]? = some key) :
    ∃ j ∈ external, ∃ m, Interface.fromApi j = .ok m ∧ m.origin = key ∧ Direct deps m name := by
  revert hit
  refine imported_inv run (fun prev => prev.names[name]? = some key → _) (by simp) ?_
  intro j mem prev m prior decoded found
  rcases (import_selected prev deps m).mp found with ⟨label,eq⟩ | ⟨_,old⟩
  · exact ⟨j,mem,m,decoded,eq,label⟩
  · exact prior old

/-- A selected origin always indexes a module under its canonical key. -/
def Registered (s : Scope) :=
  ∀ (label key : String), s.names[label]? = some key →
    ∃ m, s.modules[key]? = some m ∧ m.origin = key

private theorem Registered.install (prior : Registered s) (m : Interface) (labels : List String) :
    Registered {modules := s.modules.insert m.origin m, names := labels.foldl (·.insert · m.origin) s.names} := by
  intro label key hit
  by_cases own : m.origin = key
  · exact ⟨m,by simp [own],own⟩
  rw [installed] at hit
  split at hit
  · exact (own (Option.some.inj hit)).elim
  obtain ⟨old,found,origin⟩ := prior label key hit
  exact ⟨old,by simp [HashMap.getElem?_insert,own,found],origin⟩

theorem Registered.add (prior : Registered s) (m : Interface) (localModule : Bool) :
    Registered (s.add m localModule) :=
  prior.install m [if localModule then m.name else m.qualifiedName]

theorem Registered.importModule (prior : Registered s) (deps) (m : Interface) :
    Registered (s.importModule (dependencyAliases deps) m) :=
  prior.install m _

theorem imported_registered (run : importedScope external deps = .ok s) : Registered s :=
  imported_inv run Registered (by simp [Registered]) fun _ _ _ m ok _ => ok.importModule deps m

end ViveProofs.Effects.Package
