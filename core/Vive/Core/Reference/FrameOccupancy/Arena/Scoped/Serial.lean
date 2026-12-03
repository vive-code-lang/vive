-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Stack
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Inputs
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Serial
import Vive.Core.Reference.FrameOccupancy.Lifetime

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Machine Interleaving
open FrameOccupancy.Composition (Inputs Outputs Supply)
open Linear (serialFrame)

variable {c : Arena.Certificate src p entry}

structure Serial (c : Arena.Certificate src p entry) (policy : RunPolicy) (args : Slots)
    (outside : Counts) (tags : Tags) (f : Frame) (ks : List Continuation) (m : Memory) : Prop where
  active : Active c policy c.root args (serialFrame f ks) (Supply p.records)
  store : Valid p.records tags m
  rights : Ledger tags m (plus (worker f ks) outside)
  stack : Stack ks outside

private theorem Certificate.begin (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (valid : Initial tags c.root.decl args m exterior) (store : Valid p.records tags m) :
    Serial c policy args exterior tags (frame c.root args) [] m := by
  have start : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  refine ⟨⟨start,start.enter,⟨_,.root,.entry⟩⟩,store,?_,valid.2⟩
  simpa only [worker,frame,pile,plus_nothing,law.entered typed] using valid.1

/-- Output types and ownership agree with the declared exit. The complete
    reservation account includes unpassed credits held by the caller. -/
structure Returned (p : Checked) (q : CheckedProc) (args : Slots) (outside : Counts) (tags : Tags)
    (stop : Stop) (m : Memory) : Prop where
  store : Valid p.records tags m
  result : ∃ ok slots, stop = .returned ok slots ∧ Outputs p.records q.decl args ok slots ∧
    Ledger tags m (plus (count q.decl slots) outside)

structure Completed (p : Checked) (q : CheckedProc) (args : Slots) (outside : Counts)
    (tags : Tags) (m : Memory) (stop : Stop) (n : Memory) : Prop where
  result : ∃ later, Extends m tags n later ∧ Returned p q args outside later stop n
  balance : Arena.Balance (fun a => a.frame args) m (remaining (.stop stop n)) n
  receipts : Ownership.Appends m n

private def State (c : Arena.Certificate src p entry) (policy : RunPolicy) (args : Slots)
    (outside : Counts) (tags : Tags) : Next → Prop
  | .next f ks m => Serial c policy args outside tags f ks m
  | .stop out n => Returned p c.root args outside tags out n

theorem Serial.access (s : Serial c policy args outside tags f ks m) (law : Certificate c) :
    Requires tags f m := law.requires s.active s.rights s.stack

private theorem Serial.step (s : Serial c policy args outside tags f ks m) (law : Certificate c)
    (funds : assets f ks .capacity + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Step p policy oracle f ks m host next final) :
    ∃ later, Extends m tags (memory next) later ∧ State c policy args outside later next ∧
      Arena.Balance (assets f ks) m (remaining next) (memory next) := by
  obtain ⟨held,_,later,grow,claims⟩ := law.step s.active s.rights s.store s.stack supplied ran
  have access := grow.requires s.store (s.access law)
  obtain ⟨ready,valid,kept⟩ := s.active.now.step (grow.valid s.store) access
    (by simpa [serialFrame] using Nat.le_of_add_right_le funds) supplied ran
  refine ⟨later,grow,?_,kept⟩
  cases next with
  | next g stack n =>
    exact ⟨⟨s.active.start,ready,ran.valid supplied.1.1 s.active.past⟩,valid,claims,held⟩
  | stop out n =>
    cases out with
    | returned ok slots => exact ⟨valid,_,_,rfl,ready.2,claims⟩
    | fault =>
      have clean := (s.active.body law.control).1.ordinary f.pc
      cases ran with
      | foreign call => cases call
      | ordinary raw =>
        cases ks <;> cases InstructionStep.observed raw with
        | fault site => exact (clean site).elim

/-- Every finite prefix of the actual serial machine, with the provider's
    typed and accounted replies. The authorization applies to the current
    frame even if the run never returns. -/
theorem Certificate.serialPrefix (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Prefix p policy oracle c.root args m host f ks n final) :
    ∃ later, Extends m tags n later ∧ Serial c policy args outside later f ks n ∧
      Arena.Balance (fun a => a.frame args) m (assets f ks) n := by
  induction ran with
  | begin => exact ⟨tags,.same rfl,law.begin typed initial world,Arena.same (fun a => (a.entry ..).symm)⟩
  | next _ action ih =>
    obtain ⟨_,grown,current,held⟩ := ih
    obtain ⟨_,updated,next,kept⟩ := current.step law (held.funded funds) supplied action
    exact ⟨_,grown.trans updated,next,held.trans kept⟩

private theorem Serial.finish (s : Serial c policy args outside tags f ks m) (law : Certificate c)
    (funds : assets f ks .capacity + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Execution p policy oracle f ks m host out n final) :
    ∃ later, Extends m tags n later ∧ Run later p policy oracle f ks m host out n final ∧
      Returned p c.root args outside later out n ∧ Arena.Balance (assets f ks) m (remaining (.stop out n)) n := by
  induction ran generalizing tags with
  | stop action =>
    obtain ⟨_,grown,done,held⟩ := s.step law funds supplied action
    exact ⟨_,grown,.stop (grown.requires s.store (s.access law)) action,done,held⟩
  | next action _ ih =>
    obtain ⟨_,grown,next,kept⟩ := s.step law funds supplied action
    obtain ⟨_,later,allowed,done,rest⟩ := ih next (kept.funded funds)
    have final_ := grown.trans later
    exact ⟨_,final_,.next (final_.requires s.store (s.access law)) action allowed,done,kept.trans rest⟩

theorem Certificate.authorizedProvider (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (ran : Provider.Execution p policy oracle (frame c.root args) [] m host out n final) :
    ∃ later, Extends m tags n later ∧ Run later p policy oracle (frame c.root args) [] m host out n final ∧
      Returned p c.root args outside later out n ∧ Arena.Balance (fun a => a.frame args) m (remaining (.stop out n)) n := by
  have cost : assets (frame c.root args) [] = (fun a => a.frame args) := funext fun a => a.entry c.root args
  rw [←cost]
  exact (law.begin typed initial world).finish law (by rw [cost]; exact funds) supplied ran

theorem Certificate.provider (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (persistent : Ownership.Durable oracle)
    (ran : Provider.Execution p policy oracle (frame c.root args) [] m host out n final) :
    Completed p c.root args outside tags m out n := by
  obtain ⟨_,grown,_,done,kept⟩ := law.authorizedProvider typed initial world funds supplied ran
  exact ⟨⟨_,grown,done⟩,kept,Ownership.records persistent ran⟩

theorem Certificate.serial (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held)
    (ran : Machine.exec p policy fuel (Machine.frame c.root args) [] m = .ok (out,n)) :
    Completed p c.root args outside tags m out n :=
  law.provider typed initial world funds ⟨Ownership.Accounted.closed,fun _ _ _ _ _ _ reply => reply.elim⟩
    Ownership.durable_closed (Provider.Execution.of_exec (host := ()) ran)

end Vive.Core.Reference.Ownership.Arena.Scoped
