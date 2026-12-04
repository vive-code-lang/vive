-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Reader

/-! The actual filesystem loader derives its graph from the selected text of each resolved logical document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface ModuleGraph
open _root_.System (FilePath)
open scoped Vive.Analysis.IOOrder
open Returned

structure Loaded (path : FilePath) (source : Option String) (tab : Table) (standalone : Bool) (saved : Option String)
    (start : IO.RealWorld) (g : ModuleGraph) where
  directory : FilePath
  entry : FilePath
  middle : IO.RealWorld
  before : IO.RealWorld
  location : Returned IO.currentDir start directory middle
  canonical : Returned (overlayPath (directory / path)) middle entry before
  requested : g.requested = some (directory / path)
  closure : Closure (filesystem entry source tab standalone saved) (basename entry) g

theorem loaded (ok : Returned (ModuleGraph.load path original tab standalone saved) u graph v) :
    Nonempty (Loaded path original tab standalone saved u graph) := by
  obtain ⟨dir,t,at_,ok⟩ := then_.mp ok
  obtain ⟨entry,begin_,path_,ok⟩ := then_.mp ok
  obtain ⟨out,_,res,ok⟩ := then_.mp ok
  obtain ⟨g,rfl,ok⟩ := Returned.before.mp ok
  have all := collect res
  cases (given.mp ok).1
  exact ⟨⟨dir,entry,t,begin_,at_,path_,rfl,all.backing,all.parsed,all.labels,all.paths,all.names,all.first,all.name⟩⟩

namespace Loaded

variable {path : FilePath} {override_ : Option String} {tab : Table} {standalone : Bool} {saved : Option String}
  {u : IO.RealWorld} {g : ModuleGraph} (h : Loaded path override_ tab standalone saved u g)

theorem preferred (mem : unit ∈ g.modules) (wants : expected h.entry override_ tab unit.label unit.path = some val) :
    unit.source = val := by
  obtain ⟨src⟩ := h.closure.sources _ mem
  exact src.overlay wants

theorem first (h : Loaded path (some src) tab standalone saved u g) :
    ∃ unit, g.modules[0]? = some unit ∧ unit.label = basename h.entry ∧
      unit.source = src ∧ unit.parsed.name.text = g.root := by
  obtain ⟨unit,loc,label⟩ := h.closure.first
  have text := h.preferred (Array.mem_of_getElem? loc) (val := src) (by simp [expected,replacement,label])
  obtain ⟨bound,ident⟩ := Array.getElem?_eq_some_iff.mp loc
  exact ⟨unit,loc,label,text,by rw [h.closure.name,getElem!_pos g.modules 0 bound,ident]⟩

def aliases (entry : FilePath) (label key : String) := [label,(entry.parent.getD "." / label).toString,key]

private theorem available_hit {entry : FilePath} {tab : Table} {label key : String}
    (present : ∃ k ∈ aliases entry label key, ∃ val, tab[k]? = some val) :
    ∃ k ∈ aliases entry label key, ∃ val, tab[k]? = some val ∧ available entry tab label key = some val := by
  unfold aliases available at *
  cases a : tab[label]? with
  | some val => exact ⟨label,by simp,val,a,by simp⟩
  | none =>
    cases b : tab[(entry.parent.getD "." / label).toString]? with
    | some val => exact ⟨_,by simp,val,b,by simp⟩
    | none =>
      obtain ⟨val,loc⟩ : ∃ v, tab[key]? = some v := by simpa [a,b] using present
      exact ⟨key,by simp,val,loc,by simp [loc]⟩

theorem disk {unit : UnitSource} (mem : unit ∈ g.modules)
    (known : ∃ k ∈ aliases h.entry unit.label unit.path, ∃ text, tab[k]? = some text) :
    g.disk[unit.path]? = none := by
  obtain ⟨_,_,_,_,hit⟩ := available_hit known
  obtain ⟨source,same⟩ := h.closure.backing.original _ mem
  exact same.trans (source.external hit)

/-- When any spelling of an imported path has an open document,
    its text came from a supplied spelling, independently of disk. -/
theorem supplied (mem : unit ∈ g.modules) (ref : replacement h.entry override_ unit.label = none)
    (known : ∃ k ∈ aliases h.entry unit.label unit.path, ∃ text, tab[k]? = some text) :
    ∃ k ∈ aliases h.entry unit.label unit.path, tab[k]? = some unit.source := by
  obtain ⟨k,alias,v,at_,visible⟩ := available_hit known
  have eq := h.preferred mem (val := v) (by simp [expected,ref,visible])
  exact ⟨k,alias,by rwa [eq]⟩

theorem importAt (mem : unit ∈ g.modules) (other : unit.label ≠ basename h.entry) (active : tab[unit.path]? = some val)
    (agree : ∀ name ∈ aliases h.entry unit.label unit.path, ∀ x, tab[name]? = some x → x = val) : unit.source = val := by
  obtain ⟨k,known,supply⟩ := h.supplied mem (by simp [replacement,other]) ⟨unit.path,by simp [aliases],_,active⟩
  exact agree _ known _ supply

end Loaded

end Lexical

end ViveProofs.Diagnostics.Editor
