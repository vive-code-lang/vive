-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Delegation.Mailbox

/-! # Proving the identity transferred through a channel

    A checked sender publishes a value with the inferred name.
    The mailbox preserves that fact across intervening worker
    steps. A receive installs the value in the actual call result. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving

open Control (Known Matches Delivered payload)

variable {t : Thread} {contracts : Contracts} {d : Proc} {c : Effects.Provider} {args out : Reference.Slots}

theorem outgoing (matches_ : Matches env t.active.slots args) (ok : contracts.outgoing d c t)
    (sender : c.wait = .send) (expected_ : contracts.carrier d c = some name) (pos : payload d = some i) :
    Known env name args[i]! := by
  have checked : contracts.batches.isNone = false := by
    cases h : contracts.batches
    · simp [Contracts.carrier,Contracts.named,h] at expected_
    · rfl
  simp [Contracts.outgoing,checked,sender,expected_,pos] at ok
  rw [←ok]
  exact matches_.slot i

private theorem receives (use_ : ∀ i name, ok = true → c.wait = .receive → payload d = some i →
    contracts.carrier d c = some name → Known env name out[i]!) : Delivered contracts env d c ok out := by
  intro i
  unfold Contracts.incoming
  split
  · exact .hidden
  split
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    cases h : contracts.carrier d c
    · exact .hidden
    · exact use_ _ _ yes.1.1 yes.1.2 yes.2 h
  · exact .hidden

theorem Shipment.holds (post : Shipment d c args out mail ok after)
    (matches_ : Matches env t.active.slots args) (sent : contracts.outgoing d c t) (valid : Held contracts env mail) :
    Held contracts env after ∧ Delivered contracts env d c ok out := by
  cases post with
  | refused => exact ⟨valid,receives (fun _ _ no => by contradiction)⟩
  | other skip =>
    refine ⟨valid,receives ?_⟩
    rintro _ _ _ receiver idx
    rcases skip with empty_ | off
    · cases empty_.symm.trans idx
    · exact (off.2 receiver).elim
  | send yes _ idx data _ =>
    refine ⟨valid.put ?_,receives ?_⟩
    · intro name eq
      rw [←data]
      exact outgoing matches_ sent yes eq idx
    · intro _ _ _ wrong
      cases yes.symm.trans wrong
  | receive _ _ idx data got =>
    refine ⟨valid.remove,receives ?_⟩
    intro i name _ _ pos eq
    cases Option.some.inj (idx.symm.trans pos)
    rw [data]
    exact valid _ _ got name eq

end Delegation

end ViveProofs.Concurrency.Blocking
