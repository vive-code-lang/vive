-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Receiver

/-! Charge the current receiver to its nested handler.
    When it faults, destruction of the remaining active
    and suspended frames uses their exact inventory. The
    whole execution balances each owner, opaque handle
    and unit of capacity. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Ownership Machine Destruction
open FrameOccupancy.Composition (Certificate Inputs)
variable {s : Service σ} {req : Replay.Request p f}

theorem retired (entries : Accounts ((retained req).unwinding :: ks.map (·.unwinding)) taken_) :
    disposed req ks m = (total taken_).apply m :=
  (unwind_active (retained req).unwinding ks m).trans (unwind_inventory entries m)

theorem disposal (funds : assets (retained req) ks .capacity ≤ m.held) :
    Balance (assets (retained req) ks) m (fun _ => 0) (disposed req ks m) := by
  obtain ⟨es,ok⟩ := stack_accounts ((retained req).unwinding :: ks.map (·.unwinding))
  rw [retired ok]
  have enough : (total es).capacity ≤ m.held := by
    change Asset.capacity.units (total es) ≤ _
    rwa [Asset.stack _ ok]
  exact ⟨Nat.le_refl _,fun a => by
    have disposed := a.dispose enough
    rw [a.stack ok] at disposed
    dsimp only
    omega⟩

theorem Witness.balance (e : Witness src req policy inner m host why mem k) (nested : Accounted p inner)
    (typed : Inputs p.records req.callee.decl req.values) (entry : Asset.capacity.frame req.values ≤ m.held)
    (funds : assets f ks .capacity ≤ m.held) :
    Balance (assets f ks) m (fun _ => 0) (disposed req ks mem) := by
  obtain ⟨handler,called,⟨valid⟩,ok,run_⟩ := e
  have room : 0 < req.values.size := by
    rw [typed.arity]
    obtain ⟨_,_,_,hit,_⟩ := Foreign.callback_context called.checked
    exact (List.getElem?_eq_some_iff.mp hit).1
  have transfer := run_.balance valid called ok nested room entry
  have ack := restore (ks := ks) req room transfer
  exact ack.trans (disposal (ack.funded funds))

variable {q : CheckedProc} {initial : Memory} (cert : Certificate src p name true) (found : p.findProc? name = some q)
  (inputs : Inputs p.records q.decl args) (funds : Asset.capacity.frame args ≤ initial.held)
  (host : Accounted p s.ordinary.oracle)

include cert found inputs funds host in
private theorem beforeCall (pref : Prefix p policy s.ordinary.oracle q args initial start f stack m h) :
    Balance (fun a => a.frame args) initial (assets f stack) m := by
  induction pref with
  | begin => exact ⟨Nat.le_refl _,fun a => by rw [show assets (frame q args) [] a = a.frame args from a.entry _ _]⟩
  | next prior step ih =>
    exact ih.trans (cert.balance found inputs (prior.current host.1) (ih.funded funds) host step)

variable {inner : Oracle σ} (nested : Accounted p inner) (called : Bound s src p policy inner q args initial start)
include cert found inputs funds host nested called

theorem Raised.balanced (run_ : Raised s p policy (frame q args) [] initial start stop mem k) :
    Balance (fun a => a.frame args) initial (fun _ => 0) mem := by
  obtain ⟨_,_,_,_,pref,req,_,_,_,sent,rfl⟩ := Raised.iff_origin.mp run_
  have proof := called req _ _ _ _ _ pref sent
  have before := beforeCall cert found inputs funds host pref
  have current := pref.current host.1
  have capture := cert.called found inputs current req.site req.found req.prepared
  have allot := capture.entered .capacity
  have at_ := before.funded funds
  have actuals : Asset.capacity.frame req.values ≤ _ := Nat.le_trans (by unfold assets; omega) at_
  have rest := Witness.balance (req := req) proof nested capture.typed actuals at_
  exact before.trans rest

theorem Service.balanced (exec : s.run p policy n (frame q args) [] initial start = .ok (stop,mem,k)) :
    Balance (fun a => a.frame args) initial (remaining (.stop stop mem)) mem := by
  rcases Service.sound exec with normal|fault
  · have asset : assets (frame q args) [] = fun a => a.frame args := funext fun a => a.entry _ _
    rw [←asset]
    exact cert.execute found inputs ⟨_,.root,.entry⟩ (by rwa [asset]) host normal
  · obtain ⟨_,rfl⟩ := fault.fault
    exact fault.balanced cert found inputs funds host nested called

end Vive.Core.Reference.Provider.Synchronous
