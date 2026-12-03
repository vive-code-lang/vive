-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Execution
import Vive.Core.Reference.Interleaving.CallTree.Replay
import Vive.Core.Reference.Provider.Calls.Check

/-! Recover the serial callback result from its concurrent tree
    or directly from a completed hosted execution. For isolated
    local code there are no native replies to replay. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

theorem Selection.isolated (region : Selection p name) (isolated : Provider.Calls.Selection p name .isolated)
    (local_ : Provider.Calls.unlinked p isolated.restrictions) (found : p.findProc? name = some q)
    (silent : Quiet o) (run : Eval o d p policy (Machine.frame q args) xs tag slots) (mem : Memory) :
    xs = [] ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] mem = .ok (.returned tag slots,mem) := by
  have plain : q.decl.nativeLeaf = none := by
    apply Provider.Calls.isolated (Provider.Calls.no_imports local_) isolated.closed (Provider.Calls.member_of found)
    rw [Provider.Calls.name_of found]
    exact isolated.allowed
  have hit_ : Machine.findProc p name = .ok q := by simp only [Machine.findProc,found]
  exact (isolated.isolated found local_).mp (region.replay hit_ (by simp [plain]) silent run mem)

theorem Selection.scheduled {a : Activation} (region : Selection p name)
    (found : Machine.findProc p name = .ok q) (plain : q.decl.nativeLeaf.isNone)
    (frame : a.frame = Machine.frame q args) (stack : a.stack = []) (quiet : Quiet o)
    (complete : Hosted.run d p cfg policy (.active a) (w,h) ticks admit = .ok (.returned (.returned tag slots) grants bs,v,k)) :
    ∃ xs, Record o d p cfg policy admit (.active a) w h ticks (.returned (.returned tag slots) grants bs) v k xs ∧
      ∀ mem, Provider.Execution p policy (port d o) (Machine.frame q args) [] mem [] (.returned tag slots) mem xs := by
  obtain ⟨_,trace,body,_⟩ := (executed stack o).mp complete
  rw [frame] at body
  exact ⟨_,trace,region.replay found plain quiet body⟩

end Vive.Core.Reference.Interleaving.CallTree
