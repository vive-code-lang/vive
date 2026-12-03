-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Ledger

/-! A dispatch share and token clone add one to their own
    reference counts. Their retirements always find a
    corresponding live reference. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

private theorem copy_ (sound : Sound f start raised s cs) (pair_ : Bool) :
    Sound f start raised s ((if pair_ then .pair else .share)::cs) := by
  refine Sound.exchange (need := []) (give := [if pair_ then .pair else .share]) sound ?_ ?_ ?_ ?_
  · cases pair_ <;> exact sound.guard_
  · cases pair_ <;> intro _ <;> rfl
  · cases pair_ <;> rfl
  · cases pair_ <;> simp [Evidence]

private theorem drop_ (sound : Sound f start raised s (x::cs)) (permit : x = .share ∨ x = .pair) :
    Sound f start raised s cs := by
  rcases permit with rfl|rfl <;>
    exact Sound.exchange (need := [_]) (give := []) sound sound.guard_ (fun _ => rfl) rfl (by simp)

theorem Coupled.retain (sound : Coupled f u start raised s cs m h)
    (sent : Update m h (.retain u.id.queue) n k) : Coupled f u start raised s (.share::cs) n k := by
  cases sent
  refine ⟨copy_ sound.toSound false,sound.toLocalized,sound.cells,?_⟩
  rw [sound.state]
  simp [project,scope,shared,cloned,held,guard,Scope.state,writeCount,Nat.add_assoc]

theorem Coupled.release (sound : Coupled f u start raised s (.share::cs) m h)
    (sent : Update m h (.release u.id.queue) n k) : Coupled f u start raised s cs n k := by
  cases sent
  refine ⟨drop_ sound.toSound (.inl rfl),sound.toLocalized,sound.cells,?_⟩
  rw [sound.state]
  simp [project,scope,shared,cloned,held,guard,Scope.state,writeCount,←Nat.add_assoc]

theorem Coupled.clone (sound : Coupled f u start raised s (.share::cs) m h)
    (sent : Update m h (.atomic (.cloned u.id.token)) n k) : Coupled f u start raised s (.pair::cs) n k := by
  cases sent with | atomic op =>
  cases op with | cloned live =>
  refine ⟨copy_ (drop_ sound.toSound (.inl rfl)) true,sound.toLocalized,sound.cells,?_⟩
  simp [sound.state,project,scope,Scope.state,Cancellation.put] at live
  rw [←live,sound.state]
  simp [project,scope,shared,cloned,held,guard,Scope.state,Cancellation.retain,token,Nat.add_assoc]

theorem Coupled.retire (sound : Coupled f u start raised s (.pair::cs) m h)
    (sent : Update m h (.atomic (.released u.id.token)) n k) : Coupled f u start raised s (.share::cs) n k := by
  cases sent with | atomic op =>
  cases op with | released live =>
  refine ⟨copy_ (drop_ sound.toSound (.inr rfl)) false,sound.toLocalized,sound.cells,?_⟩
  simp [sound.state,project,scope,Scope.state,Cancellation.put] at live
  rw [←live,sound.state]
  simp [project,scope,shared,cloned,held,guard,Scope.state,Cancellation.release,token,←Nat.add_assoc]

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
