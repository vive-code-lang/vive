-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Frame

/-! A failing task sets the shared cancellation flag. Jobs
    already claimed retain their tickets through this turn. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

def signal (s : Scene) : Scene := {s with flag := true}

theorem Position.signal (cell : Position f policy flag a b c d) : Position f policy true a b c d := by
  cases cell <;> first | constructor | skip
  all_goals first | assumption | exact fun _ => rfl

theorem Sound.signal (sound : Sound f start raised s (.working r::cs)) :
    Sound f start raised (signal s) (.signalled r::cs) := by
  refine ⟨sound.unstarted,fun up => ⟨rfl,(sound.fixed up).2⟩,sound.guard_,fun i => (sound.position i).signal,?_,?_⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|known
    · rfl
    · exact (sound.tail x known).advance _ (Nat.le_refl _) (fun _ => rfl)
  · exact fun _ => .inr (.inl rfl)

theorem Coupled.signal (sound : Coupled f u start raised s (.working r::cs) m h)
    (sent : Update m h (.atomic (.set u.id.token)) n k) : Coupled f u start raised (signal s) (.signalled r::cs) n k := by
  cases sent with | atomic op =>
  cases op with | set live =>
  refine ⟨sound.toSound.signal,sound.toLocalized,sound.cells,?_⟩
  simp [sound.state,project,scope,Scope.state,Cancellation.put] at live
  rw [←live,sound.state]
  simp [project,scope,shared,cloned,held,guard,Scope.state,Cancellation.signal,token,Inventory.signal,payload]

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
