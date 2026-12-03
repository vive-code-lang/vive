-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Ledger

/-! The physical queue lends its entire remaining prefix
    to the sole guard. A load under that guard samples
    the token at the corresponding turn. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

theorem Coupled.acquire (sound : Coupled f u start raised s cs m h)
    (sent : Update m h (.acquired u.id.queue r.original) n k) : Coupled f u start raised s (.locked r::cs) n k := by
  cases sent with | acquire has =>
  simp only [sound.state,project,scope,Scope.state,install,↓reduceIte] at has
  rcases sound.guard_ with free|owned
  rotate_left
  · simp [bank,owned] at has
  simp only [free,bank,List.isEmpty_nil,↓reduceIte,Cell.ready.injEq] at has
  obtain ⟨rfl,match_⟩ := has
  have eq := payload_eq match_
  have guard_ : held (Credit.locked r::cs) = [payload start s] := by
    change r.original :: held cs = _
    rw [free,eq]
  have next := Sound.exchange (need := []) (give := [.locked r]) sound.toSound (.inr guard_) (fun _ => rfl) rfl
    (by simp [Evidence])
  refine ⟨next,sound.toLocalized,sound.cells,?_⟩
  rw [sound.state]
  simp [project,scope,shared,cloned,guard_,bank,Scope.state]

theorem Coupled.read (sound : Coupled f u start raised s (.locked r::cs) m h)
    (sent : Update m h (.atomic (.load u.id.token w)) n k) : Coupled f u start raised s (.checked r w::cs) n k := by
  cases sent with | atomic op =>
  generalize he : Cancellation.Event.load _ _ = event at op
  cases op <;> cases he
  rename_i live
  simp [sound.state,project,scope,Scope.state,Cancellation.put] at live
  rw [←live]
  let w := (token (scope u (.locked r::cs)).clones s.flag).bits
  have valid : Evidence s raised (.checked r w) := by
    have must := fun eq => (sound.fixed eq).1
    unfold Evidence w token
    cases v : s.flag <;> simp_all
  have next := Sound.exchange (need := [.locked r]) (give := [.checked r w]) sound.toSound sound.guard_
    (fun _ => rfl) rfl (by simpa using valid)
  exact ⟨next,sound.toLocalized,sound.cells,sound.state⟩

private theorem restore (sound : Coupled f u start raised s (x::cs) m h)
    (has : guard x = some v) (new : guard y = none) (same : scope u (x::cs) = scope u (y::cs))
    (sent : Update m h (.returned u.id.queue v) n k)
    (next : Sound f start raised s (y::cs)) : Coupled f u start raised s (y::cs) n k := by
  cases sent with | unlock live =>
  obtain ⟨eq,empty⟩ := sound.toSound.exclusive has
  have guard_ : held (x::cs) = [v] := by simpa [held,List.filterMap_cons,has] using empty
  have done_ : held (y::cs) = [] := by simpa [held,List.filterMap_cons,new] using empty
  simp [sound.state,project,scope,Scope.state,install,guard_,bank] at live
  refine ⟨next,sound.toLocalized,sound.cells,?_⟩
  rw [sound.state]
  simp only [project,same]
  simp [scope,Scope.state,done_,bank,eq,live]

theorem Coupled.stop (sound : Coupled f u start raised s (.checked r w::cs) m h)
    (ended : w ≠ 0 ∨ r.more = false) (sent : Update m h (.returned u.id.queue r.original) n k) :
    Coupled f u start raised s (.stopped::cs) n k := by
  obtain ⟨eq,empty⟩ := sound.toSound.exclusive (v := r.original) rfl
  have fact : Evidence s raised .stopped := by
    rcases ended with bit | no
    · exact .inr (sound.toSound.head.1 bit)
    · have jobs := (Value.buffer.inj eq).2
      left
      simp [Request.more,jobs] at no
      simp [no]
  apply restore (y := .stopped) sound rfl rfl rfl sent
  exact Sound.exchange (need := [.checked r w]) (give := [.stopped]) sound.toSound (.inl empty)
    (fun _ => rfl) rfl (by simpa using fact)

theorem Coupled.unlock (sound : Coupled f u start raised s (.reserved r::cs) m h)
    (sent : Update m h (.returned u.id.queue r.rest) n k) : Coupled f u start raised s (.working r::cs) n k := by
  obtain ⟨_,empty⟩ := sound.toSound.exclusive (v := r.rest) rfl
  apply restore (y := .working r) sound rfl rfl rfl sent
  exact Sound.exchange (need := [.reserved r]) (give := [.working r]) sound.toSound (.inl empty)
    (fun _ => rfl) rfl (by simp [Evidence])

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
