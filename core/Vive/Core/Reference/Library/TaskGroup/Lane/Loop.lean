-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Round

/-! A completed execution of a checked task lane is a finite sequence
    of task callbacks. Each one consumes the current last job and
    publishes its tagged result before any later claim. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
open Provider (Oracle Execution)
open Machine (frame)

structure Event where
  index : Nat
  job : Value
  ok : Bool
  result : Value

def event (r : Request) (ok : Bool) (v : Value) : Event := ⟨r.index.toNat,r.item,ok,v⟩

inductive History (act : Callback) : Request → Bool → List Event → Request → Bool → Prop where
  | nil : History act r c [] r c
  | next (job : Answer act r ok v m) (tail : History act (advance r ok v m) (!ok) xs t flag) :
      History act r false (event r ok v :: xs) t flag

@[simp] theorem advance_size : (advance r ok v m).jobs.size = r.jobs.size-1 := Array.size_pop

theorem Answer.smaller (job : Answer act r ok v m) : (advance r ok v m).jobs.size < r.jobs.size := by
  have enough := (Request.account job.claimed).1
  rw [advance_size]; omega

variable {r : Request} {id : Handles} {free : Value → Bool → σ → Prop} {oracle : Oracle σ} {act : Callback}

private theorem resumed
    (h : finish p q r.policy oracle (.returned false (submission id r ok v)) m start stop mem k) :
    Execution p r.policy oracle (frame q (id.args r.pool)) [] (advance r ok v m).memory start stop mem k := by
  obtain ⟨pool,ticket,item,sel,rest⟩ := h
  change some r.pool = some pool ∧ word r.index = word ticket ∧ some (outcome ok v) = some item at sel
  obtain ⟨a,b,c⟩ := sel
  have : pool = r.pool := (Option.some.inj a).symm
  have : ticket = r.index := (Value.word.inj (Option.some.inj b)).symm
  have : item = outcome ok v := (Option.some.inj c).symm
  subst pool; subst ticket; subst item
  exact rest

theorem Certificate.history {r : Request} (c : Certificate p q) (s : Services c.bindings p oracle id free act)
    (valid : Accepts s.valid r) (ready : free r.original flag h)
    (run : Execution p r.policy oracle (frame q (id.args r.pool)) [] r.memory h stop mem k) :
    ∃ xs t done_, History act r flag xs t done_ ∧ ended t done_ ∧ free t.original done_ k ∧
      mem = t.memory ∧ stop = .returned true (entrySlots q (id.args r.pool)) := by
  have local_ := s.round valid ready
  obtain ⟨_,m,next,turn,more⟩ := local_.then_ ((c.behaves local_.supplied).mp run)
  cases turn with
  | finish why queue =>
    obtain ⟨rfl,rfl,rfl⟩ := more
    exact ⟨[],r,flag,.nil,why,queue,rfl,rfl⟩
  | @accepted ok value mem' h' job queue =>
    obtain ⟨xs,t,z,trace,rest⟩ := Certificate.history (r := advance r ok value m) c s valid.next queue (resumed more)
    exact ⟨_,t,z,.next job trace,rest⟩
termination_by r.jobs.size
decreasing_by exact job.smaller

theorem History.append (left : History act a c xs b d) (right : History act b d ys e f) :
    History act a c (xs ++ ys) e f := by
  induction left with
  | nil => exact right
  | next job _ ih => exact .next job (ih right)

end Vive.Core.Reference.Library.TaskGroup.Lane
