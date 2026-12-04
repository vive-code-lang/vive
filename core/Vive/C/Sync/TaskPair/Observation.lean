-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Contract

/-! The common observation of a task-pair execution includes the returned word, invocation and reply journal, and final active allocation table. Startup is allowed to decline independently of the allocator. For each selected startup outcome only the number of clear polls can vary. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Atomic (Heap)

def Observed (c : Config) (arg : UInt64) (pick : Option UInt64) (h : Heap) (val : Option UInt64)
    (xs : List Scheduled.Note) (t : Heap) := (∃ go, Result c arg pick go val xs) ∧ t = h

end Vive.C.Sync.TaskPair
