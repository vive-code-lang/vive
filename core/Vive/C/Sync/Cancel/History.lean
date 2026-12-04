-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Cancel.Replay

/-! Every finite admitted sequence of the parsed C atomic operations, as used by actual checked cancellation wrappers, yields a replay of those source calls and a legal registry history. Token identities may be reused after final release. Within one allocation lifetime, all surviving clones observe the request. -/
namespace Vive.C.Sync.Cancel

open Core.Reference.Library
open Cancellation (Operation Response)
open Atomic (Allocator State Outcome Ready Live Checked)

structure Call where
  op : Operation
  key : UInt64
  graph : Core.Checked
  proc : Core.CheckedProc
  checked : op.checked graph proc

def Call.primitive (x : Call) (alloc : Allocator) (s : State) := request x.key (alloc s) x.op

inductive Invocations (text : String) (a : Allocator) : State → List Call → State → Prop
  | done : Invocations text a h [] h
  | step {x : Call} (ready : Ready h.heap (x.primitive a h))
      (ran : Atomic.run text h.heap (x.primitive a h) = some out)
      (tail : Invocations text a (h.next out) xs last) : Invocations text a h (x::xs) last

inductive Returned (text : String) (a : Allocator) (policy : Core.RunPolicy) (m : Core.Reference.Memory) :
    State → List Call → List Cancellation.Request → State → Prop
  | done : Returned text a policy m h [] [] h
  | step {x : Call} (ran : Plays x.op x.key text a x.graph x.proc policy m h stop out)
      (tail : Returned text a policy m (h.next out) xs replies last) :
      Returned text a policy m h (x::xs) (⟨x.op,x.key,stop⟩ :: replies) last

theorem Invocations.replay (calls : Invocations text a h xs last) (checked : Checked text) (live : Live h.heap)
    (policy : Core.RunPolicy) (m : Core.Reference.Memory) :
    ∃ replies events, Returned text a policy m h xs replies last ∧ Cancellation.Answers replies events ∧
      Cancellation.History h.project events last.project ∧ Live last.heap := by
  induction calls with
  | done => exact ⟨[],[],.done,.empty,.nil,live⟩
  | @step start out tail last x ready ran _ ih =>
    obtain ⟨answer,ev,stop,actual,replayed,moved,saw,live⟩ := correct checked x.checked a start live ready policy m
    cases Option.some.inj (actual.symm.trans ran)
    obtain ⟨results,events,rest,answers,registry,funded⟩ := ih live
    exact ⟨_,_,.step replayed rest,.next saw answers,.step moved registry,funded⟩

/-- Extend a registry history by one source-level check. A later
    allocation reusing the same address would begin a new lifetime. -/
theorem requested (lib : Checked text) (cert : Operation.check.checked p q) (a : Allocator) (h : State)
    (live : Live h.heap) (stored : h.heap key = some cell)
    (past : Cancellation.History initial (xs ++ .set key :: ys) h.project)
    (same : Cancellation.Event.created (some key) ∉ ys) (policy : Core.RunPolicy) (m : Core.Reference.Memory) :
    ∃ out, Plays .check key text a p q policy m h (.returned false #[Cancellation.packed key]) out ∧
      out.heap = h.heap ∧ out.reply.output = some 1 := by
  obtain ⟨out,event,stop,ran,plays,moved,saw,_⟩ := correct lib cert a h live (.load stored) policy m
  cases saw with
  | check =>
    have receipt := (past.append (.step moved .nil)).monotone same
    rw [receipt] at plays moved
    refine ⟨out,plays,?_⟩
    change Atomic.run text h.heap (.load key) = some out at ran
    have load_ := lib.access (q := .load key) rfl stored rfl
    cases Option.some.inj (load_.symm.trans ran)
    have ready : h.project key = some (Atomic.token cell) := by simp [State.project,Atomic.registry,stored]
    have one : cell.value = 1 := (past.append (.step (.load ready) .nil)).monotone same
    exact ⟨rfl,congrArg some one⟩

end Vive.C.Sync.Cancel
