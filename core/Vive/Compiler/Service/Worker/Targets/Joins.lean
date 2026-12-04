-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets.Threads
import Vive.Compiler.Service.Worker.Threads.Join

/-!
# Locating a failed OS operation in the actual emitted C

The only two abort cases in the pthread scope model use a live
handle. Each points to a parsed target label, frame and child
entry with the expected failure branch.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile)
open C.Service.Body.Scheduling.Threads.Join (Aborted)

namespace Family
variable {c : Product p trusted opts}

theorem abortOrigin (all : Family c) (p : Profile) (ok : pthreadLifetime all)
    (failed : Aborted (backendFor c.unit p).defs cfg (threads all p ok).body pick n s path key reason) :
    ∃ text ∈ c.unit.definitions, ∃ preprocessed piece, C.Service.Body.Parser.original p text = some preprocessed ∧
      C.Service.Body.Parser.Pthreads.snippet preprocessed key.saved.parent.frame.fn key.saved.parent.frame.next = some piece ∧
      piece.matches_ key.saved.site := by
  have origin := (threads all p ok).abortOrigin failed
  rw [texts] at origin
  exact C.Service.Body.Parser.Pthreads.selected origin

end Family

end Vive.Compiler.Service.Worker.Targets
