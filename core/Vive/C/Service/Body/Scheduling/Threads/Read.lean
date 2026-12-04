-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Trace
import Vive.C.Service.Body.Scheduling.Recording.Read

/-!
# Reading the pthread ledger of an actual execution

Record each creation and join while the native scheduler runs.
The reader produces the precise events of the certified trace.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

open Vive.Runtime.Service (RunOptions)

def read (defs : Definitions) (cfg : RunOptions) (input : Inputs) (pick : Starting.Decisions) (n : Nat) :=
  (defs.start input).bind fun a => Recording.read mark defs cfg .either (packed ∘ pick) 0 n (bootAt .effect a)

theorem Recorded.read (log : Recorded defs input cfg pick k es t) :
    Threads.read defs cfg input pick k = some (es,t) := by
  obtain ⟨_,start,flow,_⟩ := log
  rw [Threads.read,start]
  exact flow.read

end Vive.C.Service.Body.Scheduling.Threads
