-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Turn
import ViveProofs.Scheduling.Relabel.Frame
import Vive.Core.Reference.Interleaving.Agreement.Rules

/-! # Frame transitions and the protocol store

    Replacing the protocol store commutes with a data instruction.
    A call can mint bank names and an allocation can change the
    receipt table. Both operations keep the protocol component. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Authority (Store)
open Scheduler (advanceFrame)

def changedStore (g : Store) (result : Task × World) := (result.1,{result.2 with protocols := g})

open Scheduling.Relabel in
theorem advanceStore (w : World) (g : Store) :
    advanceFrame p cfg policy a {w with protocols := g} = (advanceFrame p cfg policy a w).map (changedStore g) := by
  have move : Machine.advance p policy (identity.frame a.frame) (identity.stack a.stack) w.memory =
      (Machine.advance p policy a.frame a.stack w.memory).map identity.next := by
    rw [identity_stack,show identity.frame a.frame = a.frame from rfl]
    cases Machine.advance p policy a.frame a.stack w.memory <;> simp [Except.map,identity_next]
  simpa only [identity_leaf,identity_task,changedStore] using
    identity.advanceMap (cfg := cfg) id (fun _ => g) (Scheduling.Copies.redirect_id _).symm move

export Agreement (frameStep)

theorem frameStore {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some ins)
    (ordinary : frameStep ins) (w : World) (g : Store) :
    productive p cfg policy a {w with protocols := g} = (productive p cfg policy a w).map (changedStore g) := by
  have classify : Authority.action cfg a = none ∧
      (Hosted.special a.frame.proc.code[a.frame.pc]! = false ∨ ∃ y n, ins = .step .choice y n) := by
    rw [Authority.action,site,hit site]
    cases ins <;> try exact ⟨rfl,.inl rfl⟩
    case step op _ _ => cases op <;> first | exact ⟨rfl,.inl rfl⟩ | contradiction | exact ⟨rfl,.inr ⟨_,_,rfl⟩⟩
  obtain ⟨no,ok⟩ := classify
  simp only [productive,no,Waiting.blocks,Bool.false_eq_true,if_false]
  rcases ok with plain | ⟨y,n,rfl⟩
  · rw [active_plain plain,active_plain plain,advanceStore]
  · simp only [Scheduler.active,hit site]; rfl

theorem retained {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some ins) (ordinary : frameStep ins)
    (run : productive p cfg policy a w = .ok (t,v)) : v.protocols = w.protocols := by
  have eq := frameStore (p := p) (cfg := cfg) (policy := policy) site ordinary w w.protocols
  change productive p cfg policy a w = _ at eq
  rw [run] at eq
  exact congrArg (fun pair : Task × World => pair.2.protocols) (Except.ok.inj eq)

end ViveProofs.Concurrency.Communication
