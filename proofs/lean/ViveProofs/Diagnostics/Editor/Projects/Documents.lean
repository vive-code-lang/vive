-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import ViveProofs.Packages.Loader.Input
import ViveProofs.Diagnostics.Editor.Position.Map

/-! Every installed project document is parsed from the selected overlay or disk under its actual canonical identity, including document reuse. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Compiler.Package (SourceRequest Admitted)
open _root_.System (FilePath)
open Returned
open Packages.Loader (Overlay)

abbrev Map := Std.HashMap String Document

/-- File source selected by the overlay under the resolved path. -/
def Supplied (canonical : String) (tab : Overlay) (text : String) (start stop : IO.RealWorld) :=
  match tab[canonical]? with
  | some t => t = text ∧ start = stop
  | none => Returned (IO.FS.readFile canonical) start text stop

structure Read (r : SourceRequest) (files : List String) (tab : Overlay) (key : String) (doc : Document) where
  file : String
  canonical : FilePath
  start : IO.RealWorld
  resolved : IO.RealWorld
  stop : IO.RealWorld
  included : file ∈ files
  id : key = Project.documentKey r file
  path : Returned (Vive.Surface.ModuleGraph.overlayPath file) start canonical resolved
  identity : doc.path = canonical.toString
  text : Supplied canonical.toString tab doc.map.source resolved stop

def Complete (r : SourceRequest) (files : List String) (tab : Overlay) (docs : Map) :=
  ∀ (key : String) d, docs[key]? = some d → Nonempty (Read r files tab key d)

def Ready (docs : Map) := ∀ (k : String) d, docs[k]? = some d → d = Document.parse d.path d.map.source

def Saved (old : Option PackageImage) := ∀ img, old = some img → Ready img.docs

def pickDoc (old : Option PackageImage) (key file text : String) : Document :=
  ((old.bind (·.docs[key]?)).filter (fun d => d.path == file && d.map.source == text)).getD (Document.parse file text)

theorem pickDoc_eq (known : Saved old) : pickDoc old key file text = Document.parse file text := by
  unfold pickDoc
  cases hit : old.bind (·.docs[key]?) with
  | none => rfl
  | some d =>
    obtain ⟨img,prev,got⟩ := Option.bind_eq_some.mp hit
    have ok := known _ prev _ _ got
    by_cases name : d.path = file <;> by_cases src : d.map.source = text
    all_goals simp [Option.filter,name,src] at ok ⊢
    exact ok

private theorem got_text {tab : Overlay} {key : String}
    (h : Returned ((tab[key]?).elim (IO.FS.readFile key) pure) u text v) : Supplied key tab text u v := by
  cases r : tab[key]? <;> simpa [Supplied,r,Option.elim] using h

def capture (r : SourceRequest) (tab : Overlay) (old : Option PackageImage) (path : String) (docs : Map) : IO (ForInStep Map) := do
  let canon := (← Vive.Surface.ModuleGraph.overlayPath path).toString
  let text ← (tab[canon]?).elim (IO.FS.readFile canon) pure
  let key := Project.documentKey r path
  return .yield (docs.insert key (pickDoc old key canon text))

theorem collected (known : Saved old)
    (run : Returned (forIn files ({} : Map) (capture r tab old)) u docs v) : Ready docs ∧ Complete r files tab docs := by
  apply loop_mem run (fun ds => Ready ds ∧ Complete r files tab ds) (by simp [Ready,Complete])
  intro file mem ds x next y ⟨ready,all⟩ step
  unfold capture at step
  obtain ⟨canon,mid,loc,step⟩ := then_.mp step
  obtain ⟨text,stop,get,step⟩ := then_.mp step
  cases (given.mp step).1
  dsimp only
  rw [pickDoc_eq known]
  have id := (Position.doc canon.toString text).1
  have same := Position.source canon.toString text
  constructor
  · intro k d picked
    rw [Std.HashMap.getElem?_insert] at picked
    split at picked
    · cases Option.some.inj picked
      rw [id,same]
    · exact ready _ _ picked
  · intro k d picked
    rw [Std.HashMap.getElem?_insert] at picked
    split at picked
    · rename_i eq
      cases Option.some.inj picked
      exact ⟨⟨file,canon,x,mid,stop,mem,(eq_of_beq eq).symm,loc,id,by rw [same];exact got_text get⟩⟩
    · exact all _ _ picked

end Projects

end ViveProofs.Diagnostics.Editor
