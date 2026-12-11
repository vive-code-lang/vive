-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Interface

/-! Header publication records the collected family map for each
    input file. Caller publication records the view of its direct
    imports, independent of procedure and record-shape bindings. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts FrameSource FrameInterface FamilyMap prepareFrame)
open Vive.Surface.Frame (TypeNames Callables DeclarationFamilies)
open Vive.Core.Result (bind_ok)
namespace Loader
open Std (HashMap)
open Scope (Headers Aligned Imported)

theorem assign {items : List α} {f : σ → α → Except String σ} {name : α → String}
    {seen : σ → Option β} {want : β} {key : String}
    (done : items.foldlM f start = .ok result)
    (set : ∀ x s t, f s x = .ok t → seen t = if name x = key then some want else seen s) :
    seen result = if key ∈ items.map name then some want else seen start := by
  induction items generalizing start with
  | nil => cases done; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,one,rest⟩ := bind_ok done
    rw [ih rest,set _ _ _ one,List.map_cons]
    by_cases a : name x = key <;> by_cases b : key ∈ xs.map name <;> simp_all [eq_comm]

theorem assignPure {items : List α} {f : σ → α → σ} {name : α → String}
    {seen : σ → Option β} {want : β} {key : String} (empty : seen start = none)
    (set : ∀ x s, seen (f s x) = if name x = key then some want else seen s) :
    seen (items.foldl f start) = if key ∈ items.map name then some want else none := by
  have ok := List.foldlM_pure (m:=Except String) (l:=items) (b:=start) (f:=f)
  rw [←empty]
  exact assign ok (by intro x s t eq; cases Except.ok.inj eq; exact set x s)

theorem assigned {m : HashMap String α} {key file : String} {project : α → β} {value : String → β}
    (installed : project x = value file) :
    (m.insert file x)[key]?.map project = if file = key then some (value key) else m[key]?.map project := by
  by_cases eq : file = key <;> simp [eq,HashMap.getElem?_insert,installed]

def Provides (files : Files) (fs : FamilyMap) (headers : Headers) :=
  ∀ k, headers[k]?.map FrameInterface.families = if k ∈ files.texts.map Prod.fst then some (fs.getD k {}) else none

private theorem missing {files : Files} (loaded : files.availableFamilies = .ok env) (no : key ∉ files.texts.map Prod.fst) :
    env[key]? = none := by
  cases found : env[key]? with
  | none => rfl
  | some fs =>
    obtain ⟨item,mem,eq,_⟩ := Scope.Last.hit ((Scope.available_iff loaded).mp found)
    exact (no (List.mem_map.mpr ⟨item,mem,eq⟩)).elim

theorem Provides.aligned (p : Provides files fs headers) (h : files.availableFamilies = .ok fs) : Aligned headers fs := by
  intro k
  have eq := p k
  rw [HashMap.getD_eq_getD_getElem?]
  split at eq
  · cases hit : headers[k]? <;> rw [hit] at eq
    · contradiction
    · exact Option.some.inj eq
  · rename_i no
    rw [HashMap.getD_eq_getD_getElem?,missing h no]
    cases hit : headers[k]? <;> rw [hit] at eq
    · rfl
    · contradiction

def view (h : FrameInterface) (n : String) (d : Vive.Surface.Frame.DeclarationFamily) := h.templates.lookup? n = some d

theorem imported {files : Files} (aligned : Aligned headers env) (loaded : files.availableFamilies = .ok env) :
    view {FrameInterface.importProviders calls (files.dependencies.getD k []) headers origins paths
       with published := files.publishedTemplates env (Thunk.mk fun _ => files.publicImports) k} = Scope.Visible files k := by
  funext n d
  unfold view FrameInterface.templates Vive.Surface.Frame.TemplateScope.lookup?
  dsimp only
  rw [Scope.choose]
  apply propext
  simp only [Scope.Visible,Scope.Prefer,Scope.imported_interface aligned loaded,Scope.published_iff loaded]

def Visible (files : Files) (names : List String) (headers : Headers) :=
  ∀ k, headers[k]?.map view = if k ∈ names then some (Scope.Visible files k) else none

theorem Visible.exists_iff (h : Visible f names headers) : (∃ x, headers[k]? = some x) ↔ k ∈ names := by
  have eq := h k
  split at eq <;> cases found : headers[k]? <;> simp_all

theorem Visible.lookup_iff (h : Visible f names headers) :
    (headers.getD k {}).templates.lookup? n = some d ↔ k ∈ names ∧ Scope.Visible f k n d := by
  have eq := h k
  rw [HashMap.getD_eq_getD_getElem?]
  split at eq
  · rename_i on
    cases hit : headers[k]? <;> rw [hit] at eq
    · contradiction
    · rename_i x
      have src : view x = Scope.Visible f k := Option.some.inj eq
      rw [←src]; simp [view,on]
  · rename_i off
    cases hit : headers[k]? <;> rw [hit] at eq
    · simp [off,FrameInterface.templates]
    · contradiction

end Loader

end ViveProofs.Parser.Family
