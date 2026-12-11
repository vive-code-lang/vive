-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Frames
import ViveProofs.Diagnostics.Editor.Projects.Globals.Lookups

/-! The private worker chosen by its canonical file keeps its declaration location through the complete physical index. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

theorem frame_index {doc : Document} (hit : last doc img k = some s) :
    focus (Project.frameIndex doc spec img deps a disk) k = s.location := by
  obtain ⟨idx,ps,start,done_⟩ := State.frame_setup (spec := spec) (img := img) (deps := deps) (a := a) (disk := disk) doc
  have same : idx.doc = doc := congrArg (fun e => e.1.doc) start
  rw [done_,frames]
  change focus (Project.privateHeaders idx img) k = s.location
  rw [focus,precedence,same,hit]
  rfl

end Projects.Globals

end ViveProofs.Diagnostics.Editor
