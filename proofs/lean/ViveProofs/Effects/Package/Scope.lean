-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest

/-! An image may carry a transitive dependency. A source import can name
    it only through an explicit manifest key or a selected SDK module. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

private theorem alias_step (deps : List (String × String)) (prior : HashMap String (List String))
    (name key : String) :
    name ∈ (deps.foldl (fun tab (label,id) => tab.insert id (label :: tab.getD id [])) prior).getD key [] ↔
      (name,key) ∈ deps ∨ name ∈ prior.getD key [] := by
  induction deps generalizing prior with
  | nil => simp
  | cons item rest ih =>
    obtain ⟨label,id⟩ := item
    rw [List.foldl_cons,ih,HashMap.getD_insert]
    by_cases eq : id = key
    · subst id
      simp [or_assoc,or_left_comm,or_comm]
    · simp [eq,Ne.symm eq]

theorem aliases_exact (deps : List (String × String)) (name key : String) :
    name ∈ (dependencyAliases deps).getD key [] ↔ (name,key) ∈ deps := by
  simp [dependencyAliases,alias_step]

private theorem installed (labels : List String) (prior : HashMap String String)
    (name origin : String) :
    (labels.foldl (fun tab n => tab.insert n origin) prior)[name]? =
      if name ∈ labels then some origin else prior[name]? := by
  induction labels generalizing prior with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih,HashMap.getElem?_insert]
    by_cases mem : name ∈ ns
    · simp [mem]
    · by_cases same : n = name
      · simp [same,mem]
      · simp [same,Ne.symm same,mem]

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

private def step (deps : List (String × String)) (s : Scope) (j : Lean.Json) : Result Scope := do
  return s.importModule (dependencyAliases deps) (← Interface.fromApi j)

private theorem provenance (external : List Lean.Json) (prior : Scope)
    (run : external.foldlM (step deps) prior = .ok s) (hit : s.names[name]? = some key) :
    (∃ j ∈ external, ∃ m, Interface.fromApi j = .ok m ∧ m.origin = key ∧ Direct deps m name) ∨
    prior.names[name]? = some key := by
  induction external generalizing prior with
  | nil => cases run; exact .inr hit
  | cons j js ih =>
    rw [List.foldlM_cons] at run
    cases decoded : Interface.fromApi j with
    | error e => simp [step,decoded,bind,Except.bind] at run
    | ok m =>
      simp only [step,decoded,bind,Except.bind,pure,Except.pure] at run
      rcases ih _ run with ⟨k,mem,rest⟩|installed
      · exact .inl ⟨k,List.mem_cons_of_mem _ mem,rest⟩
      rcases (import_selected prior deps m).mp installed with ⟨label,eq⟩|⟨_,old⟩
      · exact .inl ⟨j,List.mem_cons_self,m,decoded,eq,label⟩
      · exact .inr old

theorem imported_only (run : importedScope external deps = .ok s) (hit : s.names[name]? = some key) :
    ∃ j ∈ external, ∃ m, Interface.fromApi j = .ok m ∧ m.origin = key ∧ Direct deps m name := by
  rcases provenance external {} run hit with found|empty
  · exact found
  · simp at empty

/-- A selected origin always indexes a module under its canonical key. -/
def Registered (s : Scope) :=
  ∀ (label key : String), s.names[label]? = some key →
    ∃ m, s.modules[key]? = some m ∧ m.origin = key

theorem Registered.add (prior : Registered s) (m : Interface) (localModule : Bool) :
    Registered (s.add m localModule) := by
  intro label key hit
  by_cases own : m.origin = key
  · exact ⟨m,by simp [Scope.add,own],own⟩
  let alias := if localModule then m.name else m.qualifiedName
  change (s.names.insert alias m.origin)[label]? = some key at hit
  rw [HashMap.getElem?_insert] at hit
  split at hit
  · exact False.elim (own (Option.some.inj hit))
  obtain ⟨old,found,origin⟩ := prior label key hit
  exact ⟨old,by simp [Scope.add,HashMap.getElem?_insert,own,found],origin⟩

theorem Registered.importModule (prior : Registered s) (deps) (m : Interface) :
    Registered (s.importModule (dependencyAliases deps) m) := by
  intro label key hit
  by_cases own : m.origin = key
  · exact ⟨m,by simp [Scope.importModule,own],own⟩
  obtain ⟨_,hit⟩ := ((import_selected s deps m).mp hit).resolve_left (fun h => own h.2)
  obtain ⟨old,found,origin⟩ := prior label key hit
  exact ⟨old,by simp [Scope.importModule,HashMap.getElem?_insert,own,found],origin⟩

private theorem registered (external : List Lean.Json) (ok : Registered prior)
    (run : external.foldlM (step deps) prior = .ok s) : Registered s := by
  induction external generalizing prior with
  | nil => cases run; exact ok
  | cons j js ih =>
    rw [List.foldlM_cons] at run
    cases decoded : Interface.fromApi j with
    | error e => simp [step,decoded,bind,Except.bind] at run
    | ok m =>
      simp only [step,decoded,bind,Except.bind,pure,Except.pure] at run
      exact ih (ok.importModule deps m) run

theorem imported_registered (run : importedScope external deps = .ok s) : Registered s :=
  registered external (by simp [Registered]) run

end ViveProofs.Effects.Package
