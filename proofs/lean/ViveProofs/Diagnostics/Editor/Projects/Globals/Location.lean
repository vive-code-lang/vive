-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Surface

/-! An assigned document resolves its private source header before public or imported definitions, including a symlinked manifest member. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Vive.Surface (Decl)
open Lean.Lsp (Location)

def preferred (doc : Document) (spec : PackageInput) (img : PackageImage) (a : Admitted) (k : String) : Option Decl := do
  let info ← a.sources.index?
  let unit ← Project.sourceUnit? spec.request img doc info
  let parsed ← unit.parsed
  authored (a.sources.privateNames.getD unit.disk {}) k parsed.declarations.toList

def physical (doc : Document) (img : PackageImage) (k : String) := (last doc img k).bind (·.location)

def destination (doc : Document) (spec : PackageInput) (img : PackageImage) (a : Admitted) (k : String) :=
  (preferred doc spec img a k).map (address doc) <|> physical doc img k

private theorem from_image : recognize (Project.frameIndex doc spec img deps a disk) k (physical doc img k) := by
  intro loc hit
  obtain ⟨s,sel,site⟩ := Option.bind_eq_some.mp hit
  exact (frame_index sel).trans site

private theorem rebound (bs : Array Binding) (h : recognize i k f) : recognize {i with locals := bs} k f := h

/-- A private declaration wins using the original typed name token
    when retained, or the selected private worker of this canonical
    file. The dependency list and existing public symbols are arbitrary. -/
theorem located : recognize (Project.index doc spec img deps a) k (destination doc spec img a k) := by
  intro loc hit
  unfold destination preferred at hit
  unfold Project.index
  index_loops
  cases idx : a.sources.index?
  · exact from_image _ (by simpa [idx] using hit)
  rename_i info
  dsimp only
  cases picked : Project.sourceUnit? spec.request img doc info
  · exact from_image _ (by simpa [idx,picked] using hit)
  rename_i unit
  dsimp only
  cases src : unit.parsed
  · exact from_image _ (by simpa [idx,picked,src] using hit)
  rename_i parsed
  dsimp only
  rw [locals]
  have desired : (target doc (a.sources.privateNames.getD unit.disk {}) k parsed.declarations.toList <|> physical doc img k) = some loc := by
    simpa [idx,picked,src,target] using hit
  exact inherited _ (rebound _ from_image) loc desired

theorem original {d : Decl} (chosen : preferred doc spec img a n = some d) :
    focus (Project.index doc spec img deps a) n = some (doc.atSpan (declarationSite doc d)) :=
  located _ (by simp [destination,chosen,address])

end Projects.Globals

end ViveProofs.Diagnostics.Editor
