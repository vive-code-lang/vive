-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Paths
import ViveProofs.Diagnostics.Editor.Report
import ViveProofs.Diagnostics.Editor.Execution

/-! Package message normalization retains the addressed diagnosis at the canonical file and its actual open buffer. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Compiler.Package (SourceRequest)
open Vive.Surface.Frame.LocatedMessage (Address render)
open Vive.Surface.ModuleGraph (overlayPath)
open _root_.System (FilePath)
open Returned

private theorem preferred {op : IO α} {fallback : IO.Error → IO α} (h : Returned op u x v) :
    Returned (tryCatch op fallback) u x v := by
  change EStateM.tryCatch op fallback u = .ok x v
  unfold EStateM.tryCatch
  change op u = .ok x v at h
  rw [h]

private theorem moved {file : String} (known : file ∈ Project.locations r active) (nonempty : ¬file.isEmpty)
    (match_ : (Problem.inFiles (Project.locations r active) msg).file = file)
    (pref : msg.startsWith file) (found : Returned (overlayPath (Project.onDisk r file)) u path_ v) :
    Returned (Project.locate r active deps msg) u (path_.toString ++ msg.drop file.length) v := by
  have flag : ¬(file.isEmpty || !msg.startsWith file) := by simp [nonempty,pref]
  have local_ : ¬file ∉ Project.locations r active := fun h => h known
  simp only [Project.locate, match_, if_neg flag, if_neg local_, proceed]
  refine then_.mpr ⟨path_.toString,v,preferred ?_,rfl⟩
  exact then_.mpr ⟨path_,v,found,rfl⟩

/-- A recognized qualified, relative or absolute package label is
    delivered at its canonical path with the exact original line,
    optional column, diagnostic code and explanation. -/
theorem addressed {file : String} (nonempty : ¬file.isEmpty) (known : file ∈ Project.locations r active)
    (longest : Maximal (Project.locations r active) (render (some file) n a why) file)
    (found : Returned (overlayPath (Project.onDisk r file)) u path_ v) :
    Returned (Project.locate r active deps (render (some file) n a why)) u (render (some path_.toString) n a why) v := by
  have sel := (congrArg Problem.file (recognized_render known longest)).trans (address ..).1
  obtain ⟨tail,fmt⟩ := suffix n a why
  have pref : (render (some file) n a why).startsWith file := by rw [fmt,String.append_assoc]; exact starts ..
  have out := moved (deps := deps) known nonempty sel pref found
  simpa only [fmt,String.append_assoc,dropped] using out

theorem presented {idx : Index} {s : Server} {file : String} (nonempty : ¬file.isEmpty) (known : file ∈ Project.locations r active)
    (longest : Maximal (Project.locations r active) (render (some file) n a why) file)
    (found : Returned (overlayPath (Project.onDisk r file)) u (FilePath.mk idx.doc.path) v)
    (maximal : Maximal (paths idx s) (render (some idx.doc.path) n a why) idx.doc.path) (live : s.docs[idx.doc.path]? = some f) :
    ∃ message json, Returned (Project.locate r active deps (render (some file) n a why)) u message v ∧
      Published idx s (Problem.atAddress idx.doc.path n a why) message f json := by
  obtain ⟨j,shown⟩ := direct maximal live
  exact ⟨_,j,addressed nonempty known longest found,shown⟩

end Projects

end ViveProofs.Diagnostics.Editor
