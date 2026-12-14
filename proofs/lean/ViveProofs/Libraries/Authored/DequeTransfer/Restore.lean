-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

namespace ViveProofs.Libraries.Authored.DequeTransfer.Loop
open Vive.Core Reference Library

-- Reduce each fixed return mapping once as list updates.
scoped macro "restoreDeque" : tactic => `(tactic|
  (apply Array.toList_inj.mp
   simp only [moveArgs,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
     Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
   rfl))

end ViveProofs.Libraries.Authored.DequeTransfer.Loop
