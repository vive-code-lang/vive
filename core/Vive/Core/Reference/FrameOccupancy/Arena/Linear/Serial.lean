-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Execution
import Vive.Core.Reference.Provider.Prefix

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Machine Interleaving
open FrameOccupancy.Composition (Inputs Outputs Supply)
open Scheduler (Activation)

variable {c : Arena.Certificate src p entry}

/-- The active frame and its suspended callers of the serial machine. -/
def serialFrame (f : Frame) (ks : List Continuation) : Activation :=
  { frame := f, stack := ks, held := noGrants, banks := #[] }

/-- The single open pool, if any, is owned by an activation in the stack.
    Each reserved cell accounts for a single ticket held there. -/
structure Serial (law : Certificate c) (policy : RunPolicy) (args : Slots)
    (f : Frame) (ks : List Continuation) (m : Memory) : Prop where
  active : Active c policy c.root args (serialFrame f ks) (Supply p.records)
  issued : ∃ stage, Ledger stage m (worker f ks)
  store : Valid p.records (fun _ => law.ty) m

private theorem Certificate.begin (law : Certificate c) (typed : Inputs p.records c.root.decl args) (empty_ : Closed m) :
    Serial law policy args (frame c.root args) [] m := by
  have start : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have free := (law.localSlots ⟨start.proc,c.local_⟩).entry typed
  refine ⟨⟨start,start.enter,⟨_,.root,.entry⟩⟩,⟨none,empty_,?_⟩,?_⟩
  · intro k
    simp [worker,frame,pile,plus,free.zero law.root,nothing,expected]
  · intro i _ hit
    rw [empty_ i] at hit
    contradiction

private def State (law : Certificate c) (policy : RunPolicy) (args : Slots) : Next → Prop
  | .next f ks m => Serial law policy args f ks m
  | .stop out n => Closed n ∧ ∃ ok slots, out = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots

private theorem Serial.step {law : Certificate c} (s : Serial law policy args f ks m)
    (funds : assets f ks .capacity + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Step p policy oracle f ks m host next final) :
    State law policy args next ∧ Arena.Balance (assets f ks) m (remaining next) (memory next) := by
  obtain ⟨here,⟨stage,ledger⟩,store⟩ := s
  have alone : Alone law.issuers c.root.decl nothing := fun _ => rfl
  have access := law.required here ledger alone
  obtain ⟨ready,valid,kept⟩ := here.now.step store access (by simpa [serialFrame] using Nat.le_of_add_right_le funds)
    supplied ran
  obtain ⟨stage',holds,_⟩ := law.step here ledger alone supplied ran
  refine ⟨?_,kept⟩
  cases next with
  | next g stack n =>
    exact ⟨⟨here.start,ready,ran.valid supplied.1.1 here.past⟩,⟨stage',holds⟩,valid⟩
  | stop out n =>
    cases out with
    | returned ok slots => exact ⟨law.closedExit ready.2 holds,_,_,rfl,ready.2⟩
    | fault =>
      have clean := (here.body law.control).1.ordinary f.pc
      cases ran with
      | foreign call => cases call
      | ordinary raw =>
        cases ks <;> cases InstructionStep.observed raw with
        | fault site => exact (clean site).elim

/-- A declared foreign worker may return any typed, accounted frame. It does
    not receive pool registers and must leave the pool store intact. -/
theorem Certificate.serialPrefix (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed m) (funds : Asset.capacity.frame args ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Prefix p policy oracle c.root args m host f ks n final) :
    Serial law policy args f ks n ∧ Arena.Balance (fun a => a.frame args) m (assets f ks) n := by
  have initial : Asset.capacity.frame args + pending .capacity m ≤ m.held := by simpa [empty_.noPending] using funds
  induction ran with
  | begin => exact ⟨law.begin typed empty_,Arena.same (fun a => (a.entry ..).symm)⟩
  | next _ action ih =>
    obtain ⟨s,balances⟩ := ih
    obtain ⟨next,kept⟩ := s.step (balances.funded initial) supplied action
    exact ⟨next,balances.trans kept⟩

private theorem Serial.finish {law : Certificate c} (s : Serial law policy args f ks m)
    (funds : assets f ks .capacity + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Execution p policy oracle f ks m host out n final) :
    State law policy args (.stop out n) ∧ Arena.Balance (assets f ks) m (remaining (.stop out n)) n := by
  induction ran with
  | stop action => exact s.step funds supplied action
  | next action _ ih =>
    obtain ⟨next,kept⟩ := s.step funds supplied action
    obtain ⟨done,rest⟩ := ih next (kept.funded funds)
    exact ⟨done,kept.trans rest⟩

theorem Certificate.provider (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed m) (funds : Asset.capacity.frame args ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Execution p policy oracle (frame c.root args) [] m host out n final) :
    Closed n ∧ ∃ ok slots, out = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Ownership.Balance (fun a => a.frame args) m (fun a => a.frame slots) n := by
  have cost : assets (frame c.root args) [] = (fun a => a.frame args) := funext fun a => a.entry c.root args
  obtain ⟨⟨closed,_,_,rfl,outputs⟩,balance⟩ := (law.begin typed empty_).finish
    (by simpa [cost,empty_.noPending] using funds) supplied ran
  rw [cost] at balance
  exact ⟨closed,_,_,rfl,outputs,empty_.balanced closed balance⟩

/-- The serial interpreter may take the two parallel branches in
    source order. The same slot routes and resource accounting apply. -/
theorem Certificate.serial (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed m) (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Machine.exec p policy fuel (Machine.frame c.root args) [] m = .ok (out,n)) :
    Closed n ∧ ∃ ok slots, out = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Ownership.Balance (fun a => a.frame args) m (fun a => a.frame slots) n :=
  law.provider typed empty_ funds ⟨Ownership.Accounted.closed,fun _ _ _ _ _ _ reply => reply.elim⟩
    (Provider.Execution.of_exec (host := ()) ran)

end Vive.Core.Reference.Ownership.Arena.Linear
