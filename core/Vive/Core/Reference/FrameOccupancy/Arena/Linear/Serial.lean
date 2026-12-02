-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Execution

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Interleaving
open FrameOccupancy.Composition (Inputs Outputs)
open Scheduler (Activation)

variable {c : Arena.Certificate src p entry}

private theorem Certificate.walk (law : Certificate c) {a : Activation} (here : Active c policy c.root args a)
    (issued : Ledger phase m (worker a.frame a.stack)) (typed : Valid p.records (fun _ => law.ty) m)
    (funds : assets a.frame a.stack .capacity + pending .capacity m ≤ m.held)
    (ran : Machine.exec p policy fuel a.frame a.stack m = .ok (stop,n)) :
    Closed n ∧ ∃ ok slots, stop = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Arena.Balance (assets a.frame a.stack) m (fun a => a.frame slots) n := by
  induction fuel generalizing a phase m with
  | zero => cases ran
  | succ k ih =>
    obtain ⟨next,step,more⟩ := Result.bind_ok ran
    have alone : Alone law.issuers c.root.decl nothing := fun _ => rfl
    have access := law.required here issued alone
    obtain ⟨ready,world,kept⟩ := here.now.advance typed access (by omega) step
    obtain ⟨stage,ledger,_⟩ := law.machine here issued alone step
    have path := Provider.Step.valid (oracle := Provider.closed (σ := Unit))
      (supplied := Hosted.Supply p) (by intros _ _ _ _ _ _ _ _ _ _ h; contradiction)
      here.past (.ordinary (host := ()) step)
    cases next with
    | next f ks mid =>
      have now : Active c policy c.root args {a with frame := f,stack := ks} := ⟨here.start,ready,path⟩
      obtain ⟨closed,_,_,rfl,outputs,rest⟩ := ih now ledger world (kept.funded funds) more
      exact ⟨closed,_,_,rfl,outputs,kept.trans rest⟩
    | stop result mem =>
      cases more
      cases stop with
      | fault =>
        cases a with | mk f ks held banks saved =>
        cases ks <;> cases InstructionStep.observed step with
        | fault site =>
          have bad := ((here.body law.control).1.instruction site).2.2
          rcases bad with bad | bad <;> contradiction
      | returned tag slots =>
        have done : Forest c policy c.root args (.returned (.returned tag slots) a.held a.banks) :=
          .done here.start ready path
        exact ⟨(law.recovered done ⟨stage,ledger⟩).1,_,_,rfl,ready.2,kept⟩

/-- The serial interpreter may take the two parallel branches in
    source order. The same slot routes and resource accounting apply. -/
theorem Certificate.serial (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed m) (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Machine.exec p policy fuel (Machine.frame c.root args) [] m = .ok (out,n)) :
    Closed n ∧ ∃ ok slots, out = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Ownership.Balance (fun a => a.frame args) m (fun a => a.frame slots) n := by
  let first : Activation := {frame := Machine.frame c.root args,held := noGrants,banks := #[]}
  have began : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have start : Active c policy c.root args first := ⟨began,began.enter,⟨_,.root,.entry⟩⟩
  have free := (law.localSlots ⟨began.proc,c.local_⟩).entry typed
  have claims : Ledger none m (worker first.frame first.stack) :=
    ⟨empty_,fun k => by simp [worker,first,Machine.frame,pile,plus,free.zero law.root,nothing,expected]⟩
  have cost : assets first.frame first.stack = (fun a => a.frame args) := funext fun a => a.entry c.root args
  obtain ⟨closed,_,_,rfl,outputs,kept⟩ := law.walk start claims (by intro i _ hit; rw [empty_ i] at hit; contradiction)
    (by simpa [cost,empty_.noPending] using funds) ran
  rw [cost] at kept
  exact ⟨closed,_,_,rfl,outputs,empty_.balanced closed kept⟩

end Vive.Core.Reference.Ownership.Arena.Linear
