-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Inventory
import ViveProofs.Diagnostics.Editor.Navigation.Issued
import ViveProofs.Diagnostics.Editor.Navigation.Image
import ViveProofs.Packages.Loader.Checked
import ViveProofs.Packages.Loader.Files

/-! The checked file and compiler worker used in a project document come from an admitted manifest image and its overlay-aware reader. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Compiler.Package (Admitted)
open Vive.Surface (CheckedFunction)
open Vive.Surface.Package (SourceIndex)
open Packages.Loader (Input Checked)
open Returned
open Navigation (Stable AuthoredFile)
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def Reviewed (p : Option Project) := ∀ project, p = some project → Admissible project

theorem reviewed (read : Returned (Project.load args) u p v) : Reviewed (some p) := by
  intro _ eq
  cases eq
  exact loaded read

theorem stable : Stable Reviewed := by
  intro p texts path u next v prev ok
  cases p with
  | none => cases (given.mp ok).1; simp [Reviewed]
  | some p =>
    obtain ⟨q,_,run,ok⟩ := then_.mp ok
    cases (given.mp ok).1
    intro _ eq
    cases eq
    exact ((prev p rfl).refresh run).2

/-- The image, its producer and checked lexical unit behind a typed
    use in an actual editor project. The function and selected file
    share a manifest spelling and the file text equals the live buffer. -/
structure Source (p : Project) (d : Document) (f : CheckedFunction) where
  spec : PackageInput
  img : PackageImage
  a : Admitted
  info : SourceIndex
  owner : spec ∈ p.packages
  chosen : p.images[spec.request.identity]? = some (.ok img)
  captured : a.sources.index? = some info
  member : f ∈ info.functions
  file : AuthoredFile spec img d info f.path
  producer : PackageInput
  listed : producer ∈ p.packages
  identity : producer.request.identity = spec.request.identity
  build : Built producer img a
  input : Input (request producer build.deps) (build.deps.map (·.unit)) (some build.files) build.start info
  checked : Checked input

theorem source (ok : Admissible p) (spec : pkg ∈ p.packages) (chosen : p.images[pkg.request.identity]? = some (.ok img))
    (received : img.admitted = some a) (src : a.sources.index? = some info) (member : f ∈ info.functions)
    (file : AuthoredFile pkg img d info f.path) : Nonempty (Source p d f) := by
  obtain ⟨producer,listed,eq,pub⟩ := ok _ _ chosen
  obtain ⟨build⟩ := pub.built received
  obtain ⟨input⟩ := Packages.Loader.loaded build.product src
  obtain ⟨checked⟩ := input.checked member
  exact ⟨⟨pkg,img,a,info,spec,chosen,src,member,file,producer,listed,eq,build,input,checked⟩⟩

theorem Source.acquired (h : Source p d fn) : Packages.Loader.Acquired h.build.files h.input.root h.file.unit := by
  apply h.input.source_file _ h.file.syntax_
  rw [←h.checked.original]
  exact h.file.member

theorem Source.parsed (h : Source p d fn) : ∃ path,
    Effects.Package.Manifest.Parsed fn.path path d.map.source (some h.file.parsed) h.file.unit.framed := by
  obtain ⟨_,path,_,_,src⟩ := h.acquired
  rw [h.file.syntax_,h.file.text,←h.file.disk] at src
  exact ⟨path,src⟩

theorem Source.worker (h : Source p d fn) : Inference.Origins.Worker h.checked.units fn := h.checked.worker h.member

end Projects

end ViveProofs.Diagnostics.Editor
