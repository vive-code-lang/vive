-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Frames
import ViveProofs.Diagnostics.Editor.Projects.Globals.Lookups

/-! The private worker chosen by its canonical file keeps its declaration location through the complete physical index. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

private theorem ending (doc : Document) (spec : PackageInput) (img : PackageImage) (deps a disk) :
    ∃ idx file ps, Project.frameIndex doc spec img deps a disk =
      ((Project.privateHeaders idx img).methodUses a.modules file).frames ps := by
  unfold Project.frameIndex
  index_loops
  generalize (forIn (deps ++ [img]) (MProd.mk _ _) _ : Id (MProd Index SymbolCatalog)) = pair
  obtain ⟨idx,syms⟩ := pair
  dsimp only
  split <;> exact ⟨_,_,_,rfl⟩

theorem frame_index {doc : Document} (hit : last doc img k = some s) :
    focus (Project.frameIndex doc spec img deps a disk) k = s.location := by
  obtain ⟨idx,file,ps,done_⟩ := ending doc spec img deps a disk
  have same := State.indexed_doc (spec := spec) (img := img) (deps := deps) (a := a) (disk := disk) doc
  rw [done_,State.frames] at same
  change idx.doc = doc at same
  rw [done_,frames]
  change focus (Project.privateHeaders idx img) k = s.location
  rw [focus,precedence,same,hit]
  rfl

end Projects.Globals

end ViveProofs.Diagnostics.Editor
