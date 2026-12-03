-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Primitive
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Layouts.Declaration

/-! Stock protocol libraries are selected only by an exact
    two-word import header. The scope accumulates these imports
    in reverse declaration order, as used by the typed workers. -/
namespace ViveProofs.CoreSyntax.Linked.Libraries
open Vive.Std (Library)
open Vive.Source (Declaration Module)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (importItem Item classify)
open Header (bind_iff)

def read : List String → Option Library
  | ["import",dep] => (Library.resolve dep).toOption
  | _ => none

theorem read_iff : read words = some lib ↔ words = ["import",lib.name] := by
  constructor
  · intro ok
    unfold read at ok
    split at ok
    · rename_i dep
      cases hit : Library.resolve dep <;> simp [hit,Except.toOption] at ok
      subst lib
      rw [Protocol.library_iff.mp hit]
    · contradiction
  · rintro rfl
    have hit : Library.resolve lib.name = .ok lib := Protocol.library_iff.mpr rfl
    simp [read,hit,Except.toOption]

theorem imported : importItem loc dep = .ok (.library lib) ↔ dep = lib.name := by
  rw [←Protocol.library_iff]
  unfold importItem
  cases Library.resolve dep <;> simp only [pure_bind]
  · split <;> simp [throw,bind,Except.bind,pure,Except.pure]
  · simp [pure,Except.pure]

theorem classify_iff : classify path d = .ok (.library lib) ↔ d.header.words = ["import",lib.name] := by
  constructor
  · intro h
    unfold classify at h
    dsimp only at h
    split at h
    · repeat' split at h
      all_goals cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    · cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    case h_3 =>
      rename_i dep eq
      rw [imported.mp h] at eq
      exact eq
    case h_8 => obtain ⟨_,_,h⟩ := bind_iff.mp h; cases h
    all_goals cases h
  · intro raw
    have lead : (locatedLine path d.header).words = ["import",lib.name] := raw
    simp [classify,Declaration.words,lead,raw,Inputs.nominalHead,imported]

def projection : Projection Library where
  view f := f.imports.reverse
  item | .library lib => some lib | _ => none
  empty_ _ := rfl
  append_ _ _ i := by cases i <;> simp [Inputs.append]

private theorem selects (path : String) (d : Declaration) : projection.select path d = read d.header.words := by
  apply Option.ext
  intro lib
  change projection.select path d = some lib ↔ read d.header.words = some lib
  rw [read_iff,←classify_iff (path := path)]
  unfold Projection.select
  cases classify path d with
  | error => simp [Except.toOption]
  | ok i => cases i <;> simp [projection,Except.toOption]

def headers (m : Module) := m.declarations.toList.map (·.header.words)

theorem inventory (h : parseModule m = .ok f) : f.imports.reverse = (headers m).filterMap read := by
  have inv := (projection.inventory h).2
  rw [funext (selects _)] at inv
  simpa [headers,projection,List.filterMap_map,Function.comp_def] using inv

def next (started : Bool) (d : Declaration) := started || d.header.words.head? != some "import"

private theorem append_ (doc : Inputs) (item : Item) : (doc.append item).started = doc.started := by cases item <;> rfl

private theorem started (step : Inputs.add doc d = .ok out) :
    out.started = next doc.started d ∧ (∀ lib : Library, d.header.words = ["import",lib.name] → doc.started = false) := by
  unfold Inputs.add at step
  obtain ⟨item,kind,step⟩ := bind_iff.mp step
  dsimp only at step
  split at step
  · split at step
    · cases step
    · rename_i off
      cases step
      exact ⟨rfl,fun _ _ => Bool.eq_false_iff.mpr off⟩
  · rename_i other
    cases step
    refine ⟨append_ _ _,fun lib ws => ?_⟩
    have same := Except.ok.inj (kind.symm.trans (classify_iff.mpr ws))
    exact (other lib same).elim

def Leading (ws : List (List String)) := ∀ w ∈ ws, w.head? = some "import"

private theorem first {lib : Library} {ds : List Declaration} (steps : ds.foldlM Inputs.add doc = .ok out)
    (hit : ds.map (·.header.words) = pre ++ ["import",lib.name]::post) :
    doc.started = false ∧ Leading pre := by
  induction ds generalizing doc pre with
  | nil => cases pre <;> simp at hit
  | cons d ds ih =>
    rw [List.foldlM_cons,bind_iff] at steps
    obtain ⟨_,step,rest⟩ := steps
    obtain ⟨update,initial⟩ := started step
    cases pre with
    | nil => exact ⟨initial lib (List.cons.inj hit).1,by simp [Leading]⟩
    | cons w ws =>
      obtain ⟨rfl,headers_⟩ := List.cons.inj hit
      obtain ⟨before,tail⟩ := ih rest headers_
      rw [update] at before
      simp [next] at before
      exact ⟨before.1,List.forall_mem_cons.mpr ⟨before.2,tail⟩⟩

structure Scope (m : Module) (imports : List Library) : Prop where
  ordered : imports.reverse = (headers m).filterMap read
  leading : ∀ (lib : Library) pre post, headers m = pre ++ ["import",lib.name]::post → Leading pre

theorem scope (run : parseModule m = .ok out) : Scope m out.imports := by
  refine ⟨inventory run,fun lib pre post hit => ?_⟩
  rw [parseModule,←Array.foldlM_toList] at run
  exact (first run hit).2

theorem Scope.member (s : Scope m imports) : lib ∈ imports ↔ ∃ d ∈ m.declarations.toList, d.header.words = ["import",lib.name] := by
  have eq : lib ∈ imports ↔ lib ∈ imports.reverse := List.mem_reverse.symm
  rw [eq,s.ordered]
  simp [headers,List.mem_filterMap,read_iff]

theorem same {r : Declaration → Declaration → Prop} (ds : Layouts.Matches r xs ys)
    (eq : ∀ d e, r d e → e.header = d.header) :
    ys.map (·.header.words) = xs.map (·.header.words) := by
  induction ds with
  | nil => rfl
  | cons d _ ih => simp [eq _ _ d,ih]

theorem Scope.original (s : Scope t imports) (retained : headers t = headers m) : Scope m imports :=
  ⟨s.ordered.trans (by rw [retained]),fun lib pre post hit => s.leading lib pre post (retained.trans hit)⟩

end ViveProofs.CoreSyntax.Linked.Libraries
