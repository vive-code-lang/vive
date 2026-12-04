-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Cancel.Receipt

/-! A selected cancellation body executes through its actual typed graph under the parsed C provider. One admitted invocation gives a concrete public token response and the corresponding registry transition. This discharges the provider state premise at the reached operation. -/
namespace Vive.C.Sync.Cancel

open Core.Reference.Library
open Cancellation (Operation)
open Dialogue (Completion Output)

private theorem single {res : Core.Reference.Slots} {a : Output} (zero : a.matches args res[0]!) : Dialogue.Layout.holds #[a] args res := by
  intro i bound
  have lt : i<1 := bound
  have : i=0 := by omega
  subst i
  exact zero

private theorem pair {res : Core.Reference.Slots} {a b : Output} (zero : a.matches args res[0]!) (one : b.matches args res[1]!) :
    Dialogue.Layout.holds #[a,b] args res := by
  intro i bound
  have lt : i<2 := bound
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact zero
  · exact one

theorem Receipt.ends (recorded : Receipt k op reply event stop)
    (given : let q := request k allocation op
      Transfer.Replied oracle q.op.symbol q.args m h (q.response reply m) last) :
    Completion p oracle op.script (Cancellation.source k m policy) h stop m last := by
  cases recorded
  all_goals apply Completion.one given
  all_goals first
    | exact single rfl
    | exact pair rfl rfl
    | exact pair rfl ⟨_,rfl⟩
    | exact Completion.done
    | skip
  case check.next val =>
    apply Completion.branch
    change Completion _ _ (if val == 0 then _ else _) _ _ (.returned (val == 0) _) _ _
    cases val == 0 <;> exact Completion.done

abbrev Plays (op : Operation) (k : UInt64) (text : String) (alloc : Atomic.Allocator)
    (p : Core.Checked) (q : Core.CheckedProc) (policy : Core.RunPolicy) (mem : Core.Reference.Memory)
    (h : Atomic.State) (stop : Core.Reference.Machine.Stop) (out : Atomic.Outcome) :=
  Dialogue.Replays (Atomic.driver text alloc) p policy q (op.arguments k) mem h stop mem (h.next out)

theorem receipted (lib : Atomic.Checked text) {op : Operation} (ok : op.checked p q)
    (alloc : Atomic.Allocator) (h : Atomic.State) (live : Atomic.Live h.heap)
    (ready : Atomic.Ready h.heap (request key (alloc h) op)) (policy : Core.RunPolicy) (mem : Core.Reference.Memory) :
    ∃ out event stop, Atomic.run text h.heap (request key (alloc h) op) = some out ∧
      Plays op key text alloc p q policy mem h stop out ∧
      Cancellation.Change h.project event (h.next out).project ∧
      Receipt key op out.reply event stop ∧ Atomic.Live out.heap := by
  obtain ⟨out,ran⟩ := lib.total ready
  have matched := lib.refines live ready
  rw [ran] at matched
  obtain ⟨event,stop,got,change_⟩ := receipt ready matched.symm
  obtain ⟨d,site⟩ := bound (k := key) (allocation := alloc h) ok
  have given := Atomic.supplied (mem := mem) site (Cancel.alloc op) ran
  have script := got.ends (p := p) (policy := policy) given
  have done_ := script.replay ok.behavior Atomic.coherent
  rw [op.frame] at done_
  exact ⟨out,event,stop,ran,done_,change_,got,lib.live live ready ran⟩

theorem correct (lib : Atomic.Checked text) {op : Operation} (ok : op.checked p q)
    (alloc : Atomic.Allocator) (h : Atomic.State) (live : Atomic.Live h.heap)
    (ready : Atomic.Ready h.heap (request key (alloc h) op)) (policy : Core.RunPolicy) (mem : Core.Reference.Memory) :
    ∃ out event stop, Atomic.run text h.heap (request key (alloc h) op) = some out ∧
      Plays op key text alloc p q policy mem h stop out ∧
      Cancellation.Change h.project event (h.next out).project ∧
      Cancellation.Response key op event stop ∧ Atomic.Live out.heap := by
  obtain ⟨out,event,stop,ran,plays,moved,receipt_,valid⟩ := receipted lib ok alloc h live ready policy mem
  exact ⟨out,event,stop,ran,plays,moved,receipt_.response,valid⟩

end Vive.C.Sync.Cancel
