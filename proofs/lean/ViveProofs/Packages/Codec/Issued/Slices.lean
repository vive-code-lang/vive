-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Inputs
import Vive.Core.ExclusiveSlices.Generation
import Vive.Core.Result.Lists

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Result ExclusiveSlices
open Check (WorkerOrigin)

private theorem group (given : d ∈ xs) (done : lowerProc records scope ids edits n pairs bound d = .ok g) :
    ∀ q ∈ g.members, WorkerOrigin xs q := by
  cases group_origin done with
  | ordinary _ read =>
    exact List.forall_mem_singleton.mpr (.rewrite d given rfl (Result.mapM_size read))
  | child _ layout _ inputs =>
    have leaf := layout.leaf
    simp only [Group.members,List.forall_mem_cons,List.forall_mem_map]
    rw [inputs.shape]
    exact ⟨.adapter leaf rfl,fun _ _ => .adapter leaf rfl⟩

theorem slice_origin (done : lower p hs ext pkg retain templates = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, WorkerOrigin p.procs d := by
  refine generationWith done (fun d m => .rewrite d m rfl rfl) (fun h => .adapter h.leaf h.private_) ?_ ?_
  · intro base scope n src name site issuer target d kind v r _ _ _ made
    obtain ⟨_,_,_,leaf,rfl⟩ := edit_installed made
    rw [placed_shape]
    exact .adapter leaf rfl
  exact fun mem got => group mem got

theorem sliced (given : Parsed p) (done : lower p hs ext pkg retain templates = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, Bare d := fun _ member => bare given (slice_origin done _ member)

end ViveProofs.Packages.Codec.Issued
