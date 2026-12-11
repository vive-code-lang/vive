-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest
import ViveProofs.Effects.Package.Manifest.Observation

/-! The filesystem supplies the canonical paths and underlying file
    contents. The loader checks the package prefix and selects an
    overlay at the exact resolved path when one is present. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access dependencies readFile physicalFiles load)
open System (FilePath)

abbrev Overlay := Std.HashMap String String

structure Opened (o : Observation IO) (dir : FilePath) (pkg : String) (specs : List ModuleSpec)
    (choices : Vive.Source.Implementations) (overlay : Overlay) (r : Access IO)
    (templates : Vive.Surface.Frame.DeclarationFamilies := {}) (dep : Scope := {}) : Prop where
  identity : r.identity = pkg
  root : o.Returns (IO.FS.realPath dir) r.root
  file : r.read = readFile overlay r.root pkg
  physical : o.Returns (physicalFiles pkg r.read specs choices overlay templates dep) r.physical

theorem opened (run : Observation IO) (done_ : run.Returns (inputFiles dir pkg ordinary specs external choices overlay templates) out) :
    ∃ r dep, Opened run dir pkg specs choices overlay r templates dep ∧ dependencies external = .ok dep ∧
      run.Returns (load r ordinary specs dep) out := by
  unfold inputFiles at done_
  obtain ⟨root,found,done_⟩ := run.then_ done_
  obtain ⟨dep,read,done_⟩ := run.then_ done_
  obtain ⟨core,base,done_⟩ := run.then_ done_
  exact ⟨⟨root,pkg,readFile overlay root pkg,core⟩,dep,⟨rfl,found,rfl,base⟩,run.check read,done_⟩

def Contents (o : Observation IO) (overlay : Overlay) (p : FilePath) (text : String) :=
  overlay[p.toString]? = some text ∨ (overlay[p.toString]? = none ∧ o.Returns (IO.FS.readFile p) text)

def Located (o : Observation IO) (overlay : Overlay) (root : FilePath) (file path text : String) :=
  ∃ p, o.Returns (Vive.Surface.ModuleGraph.overlayPath (root / file)) p ∧ p.toString = path ∧
    path.startsWith (root.toString ++ "/") ∧ Contents o overlay p text

theorem file_read {o : Observation IO} (ok : o.Returns (readFile overlay root pkg file) (path,text)) :
    Located o overlay root file path text := by
  unfold readFile at ok
  obtain ⟨p,origin,ok⟩ := o.then_ ok
  split at ok
  · rename_i inside
    obtain ⟨_,_,ok⟩ := o.then_ ok
    obtain ⟨src,read,ok⟩ := o.then_ ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (o.returned ok)
    refine ⟨p,origin,rfl,inside,?_⟩
    cases choice : overlay[p.toString]? <;> rw [choice] at read
    · exact .inr ⟨choice,read⟩
    · exact .inl ((o.returned read).symm ▸ choice)
  · obtain ⟨_,fail,_⟩ := o.then_ ok
    exact (o.failed fail).elim

theorem Opened.located {file : String} (begin_ : Opened o dir pkg specs choices overlay r templates dep) (ok : o.Returns (r.read file) (path,text)) :
    Located o overlay r.root file path text := by
  rw [begin_.file] at ok
  exact file_read ok

end ViveProofs.Effects.Package.Manifest
