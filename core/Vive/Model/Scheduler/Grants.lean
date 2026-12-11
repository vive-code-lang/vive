-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.State
import Vive.Std.Model

/-! Entry and return obligations shared by the scheduler and Core interleaving proofs. -/

namespace Vive.Model.Scheduler

open Vive.Runtime.Service (Grants granted)
open Standard (Ctx Local Shared)

/-- The Standard service starts with both FIFO ends, a publication and a transaction. -/
def fullGrants (slots : Nat) : Grants := ⟨slots, .both, true, true⟩

theorem initialized (a : Grants) (id : Nat) :
    (Standard.model 1 Standard.ticket id).rep a.territory a.entry (a.initial id) a.shared := by
  refine ⟨⟨System.initial_rep _, ⟨rfl, ?_, fun _ _ => rfl, ?_⟩⟩, ?_, ?_⟩
  · intro side _; cases side <;> rfl
  · intro _ h; cases h
  · cases present : a.publication <;> simp only [Grants.territory, Grants.entry,
      Grants.initial, granted, present, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact Frame.Rep.empty | exact Frame.Rep.held True.intro
  · cases present : a.transaction <;> simp only [Grants.territory, Grants.entry,
      Grants.initial, granted, present, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact Frame.Rep.empty | exact Frame.Rep.held ⟨rfl, rfl, rfl, rfl⟩

theorem validWorld (a : Grants) (id : Nat) :
    (Standard.model 1 Standard.ticket id).world a.shared := by
  exact ⟨⟨True.intro, by constructor <;> simp [Grants.shared]⟩,
    Publish.empty_valid _, ⟨by change 0 ≤ 1; decide, Or.inl rfl⟩⟩

/-- The runtime observations on either return depend on what this entry received. -/
structure Returned (a : Grants) (id : Nat) (issued : List System.Identity) (x : Local)
    (g : Shared 3) : Prop where
  receipts : (x.1.1.flatMap System.Row.terminalIds).Perm issued
  once : (x.1.1.flatMap System.Row.terminalIds).Nodup
  closed : g.1.2.ends = {}
  drained : g.1.2.pending = []
  publication : if a.publication then ∃ cell, x.2.1 = some cell ∧
      AtomicLibrary.Granted Standard.ticket cell g.2.1 ∧
      g.2.1.plainRead cell.cursor Standard.ticket.slot = .ok cell.value
    else x.2.1 = none
  transaction : if a.transaction then ProtocolLibrary.Settled id g.2.2 else x.2.2 = none

/-- Extract the observations promised by a represented terminal grant state. -/
theorem returned {a : Grants} {id : Nat} {t : Ctx}
    (rep : (Standard.model 1 Standard.ticket id).rep a.territory t x g)
    (world : (Standard.model 1 Standard.ticket id).world g) (exitTy : a.terminal t)
    (births : (System.born x.1.1).Perm issued) : Returned a id issued x g := by
  obtain ⟨released, noEnds, observed, settled⟩ := exitTy
  obtain ⟨receipts, once⟩ := System.receipts_on_return rep.1.1 released
  have closed := (Channel.Fits.ends rep.1.2).trans noEnds
  refine ⟨receipts.trans births, once, closed, world.1.2.drained (by rw [closed]), ?_, ?_⟩
  · have fit := rep.2.1
    change Frame.Rep (AtomicLibrary.model Standard.ticket) _ (granted a.publication ())
      t.2.1 x.2.1 at fit
    rw [observed] at fit
    cases present : a.publication <;> rw [present] at fit <;> simp only [granted,
      Bool.false_eq_true, ↓reduceIte] at fit ⊢
    · generalize hx : x.2.1 = v at fit ⊢
      cases fit; rfl
    · generalize hx : x.2.1 = v at fit ⊢
      cases fit with | held valid => exact ⟨_, rfl, valid⟩
  · have fit := rep.2.2
    change Frame.Rep (ProtocolLibrary.model id) _ (granted a.transaction true)
      t.2.2 x.2.2 at fit
    rw [settled] at fit
    cases present : a.transaction <;> rw [present] at fit <;> simp only [granted,
      Bool.false_eq_true, ↓reduceIte] at fit ⊢
    · generalize hx : x.2.2 = v at fit ⊢
      cases fit; rfl
    · generalize hx : x.2.2 = v at fit
      cases fit with | held valid => exact valid.2.2

end Vive.Model.Scheduler
