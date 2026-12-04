-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Channel.Packets

/-!
# Advancing the FIFO history through a runtime call

A committed send appends its argument once. A committed receive
produces exactly the next unread send and advances the consumed
prefix once. Refusal leaves the shared queue intact.
-/
namespace Vive.C.Service.Runtime

namespace Channel
variable {f z : Frame}

theorem sent (hit : send true f = .ok (.returned b z)) :
    (b = some false ∧ z.queue = f.queue) ∨
    ∃ log, b = some true ∧ f.queue.rx = true ∧ f.queue.full = false ∧
      f.queue.journal.record f.args.alloc f.args.word = .ok log ∧
      z.queue = {f.queue with full := true,pending := f.args.word,journal := log} := by
  unfold send at hit
  dsimp only at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
    exact .inl ⟨rfl,rfl⟩
  · rename_i admitted
    have valid : f.queue.rx ∧ f.queue.full = false := by
      have : (f.queue.rx && f.args.io && !f.queue.full) = true := by simpa using admitted
      simp at this
      exact ⟨this.1.1,this.2⟩
    cases run : f.queue.journal.record f.args.alloc f.args.word <;>
      simp only [run,bind,Except.bind,pure,Except.pure,if_true] at hit
    · contradiction
    · cases hit
      exact .inr ⟨_,rfl,valid.1,valid.2,rfl,rfl⟩

theorem received (hit : recv true f = .ok (.returned b z)) :
    (b = some false ∧ z.queue = f.queue) ∨
    (b = some true ∧ f.queue.full = true ∧ z.queue = {f.queue with full := false,received := (f.queue.received+1)%2^64}
      ∧ z.local_.hasLast = true ∧ z.local_.last = f.queue.pending ∧ (f.args.output → z.output = some f.queue.pending)) := by
  unfold recv at hit
  dsimp only at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
    exact .inl ⟨rfl,rfl⟩
  · rename_i yes
    have live : f.args.io ∧ f.queue.full := by simpa using yes
    cases hit
    exact .inr ⟨rfl,live.2,rfl,rfl,rfl,fun end_ => by simp [Frame.wake,end_]⟩

theorem fifo (ok : f.queue.Valid) (hit : recv true f = .ok (.returned (some true) z)) :
    z.queue.received = f.queue.received+1 ∧ f.queue.journal.sent[f.queue.received]? = some z.local_.last := by
  rcases received hit with ⟨bad,_⟩ | ⟨_,full,eq,_,last,_⟩
  · cases bad
  · rw [eq,last]
    exact ⟨Nat.mod_eq_of_lt ok.fits,ok.next full⟩

theorem send_valid (ok : f.queue.Valid) (hit : send true f = .ok (.returned b z)) : z.queue.Valid := by
  rcases sent hit with ⟨_,same⟩ | ⟨_,_,live,vacant,run,state⟩
  · exact same.symm ▸ ok
  · rw [state]
    exact ok.append live vacant run

theorem recv_valid (ok : f.queue.Valid) (hit : recv true f = .ok (.returned b z)) : z.queue.Valid := by
  rcases received hit with ⟨_,same⟩ | ⟨_,full,eq,_⟩
  · exact same.symm ▸ ok
  · rw [eq]
    exact ok.consume full

theorem close_valid (ok : f.queue.Valid) (hit : close f = .ok (.returned b z)) : z.queue.Valid := by
  cases hit
  change (if f.args.tx then {f.queue with tx := false} else {f.queue with rx := false,full := false}).Valid
  split <;> first | exact ok.shut_tx | exact ok.shut_rx

end Channel

end Vive.C.Service.Runtime
