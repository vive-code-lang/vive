-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Resolution
import ViveProofs.Parser.Family.Lines.Projection.Imports
import ViveProofs.Diagnostics.Captured.Scope

/-! Lexical template bindings come from the name table installed before
    dependency expansion. The published frame interface preserves that view. -/
namespace ViveProofs.Parser.Family.Loader
open Vive.Source (Files FileNames FrameInterface HeaderProviders FamilyMap)
open Vive.Surface.Frame (Codes)
open Vive.Core.Result (bind_ok)
open Lines.Projection
open Std (HashMap)

structure Snapshot where
  names : HashMap String FileNames
  families : FamilyMap
  codes : Codes

def Snapshot.lexical (s : Snapshot) (files : Files) : Files :=
  {files with names := s.names,families := s.families}

def Snapshot.imports (s : Snapshot) (files : Files) (path : String) :=
  ((s.lexical files).templateScopes s.families {}).get path

/-- An unbound loader reads the inventory itself. A supplied name table
    must already describe the families declared by the retained texts. -/
def SourceBacked (files : Files) :=
  files.names.isEmpty ∨ files.availableFamilies = .ok files.families

theorem inventory (ok : Files.bindFileNames files symbol = .ok linked) (source_ : SourceBacked files) :
    linked.availableFamilies = .ok linked.families ∧ linked.texts = files.texts ∧
      linked.templateBindings = files.templateBindings := by
  simp only [Files.bindFileNames,pure_bind] at ok
  split at ok
  · rename_i bound_
    cases Except.ok.inj ok
    exact ⟨source_.resolve_left (by simpa using bound_),rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,read,ok⟩ := bind_ok ok
  obtain ⟨_,_,_,rfl⟩ := Diagnostics.Captured.published_data ok
  refine ⟨?_,rfl,rfl⟩
  change files.discoverFamilies.map Prod.fst = _
  rw [read]
  rfl

theorem planned (ok : Files.planHeaders files keys templates codes types symbol = .ok plan)
    (start : Books codes) : ∀ x ∈ plan.sources, SourceRead files plan.templates x := by
  unfold Files.planHeaders at ok
  obtain ⟨expanded,gen,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact (declarationCodes gen start).2

open Vive.Source in
/-- The stored expansion reconstructs the same header as a fresh read. -/
theorem headers_eq (read : SourceRead files templates x) (exports bindings) :
    x.headers exports bindings =
      prepareFrame x.source (some x.file) (templates x.file) exports bindings x.codes := by
  rw [ExpandedSource.headers,read.expansion,prepareFrame]

theorem scopes (ok : Files.planHeaders files keys {} codes types symbol = .ok plan) :
    plan.scopes.map Prod.fst = keys ∧ plan.templates = (files.templateScopes files.families {}).get := by
  unfold Files.planHeaders at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  constructor
  · simp [List.map_map,Function.comp_def]
  · simp

private theorem assign {items : List α} {f : σ → α → σ} {name : α → String}
    {seen : σ → Option β} {want : β} {key : String}
    (set : ∀ x s, seen (f s x) = if name x = key then some want else seen s) :
    seen (items.foldl f start) = if key ∈ items.map name then some want else seen start := by
  induction items generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,set]
    by_cases eq : name x = key
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem published (p : HeaderProviders) (files plan seed symbol) (key : String) :
    (p.imports files plan seed symbol)[key]?.map FrameInterface.templates =
      if key ∈ plan.scopes.map Prod.fst then some (plan.templates key) else none := by
  have empty : ({} : HashMap String FrameInterface)[key]?.map FrameInterface.templates = none := by simp
  rw [←empty]
  unfold HeaderProviders.imports
  refine assign (name := Prod.fst) (seen := fun m : HashMap String FrameInterface => m[key]?.map FrameInterface.templates)
    (start := {}) (items := plan.scopes) ?_
  rintro ⟨file,paths⟩ s
  by_cases eq : file = key <;> simp [HashMap.getElem?_insert,eq]

end ViveProofs.Parser.Family.Loader
