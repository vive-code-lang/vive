-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Turn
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

theorem advanceStore (w : World) (g : Store) :
    advanceFrame p cfg policy a {w with protocols := g} = (advanceFrame p cfg policy a w).map (changedStore g) := by
  unfold advanceFrame
  simp only [Scheduler.privateBanks,pure,Except.pure,bind,Except.bind,Except.map]
  repeat' first | rfl | (split <;> try simp only [*])

export Agreement (frameStep)

theorem frameStore {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some ins)
    (ordinary : frameStep ins) (w : World) (g : Store) :
    productive p cfg policy a {w with protocols := g} = (productive p cfg policy a w).map (changedStore g) := by
  have no : Authority.action cfg a = none := by
    unfold Authority.action
    rw [site]
    split <;> first | rfl | (rename_i eq; cases eq; contradiction)
  simp only [productive,no,Waiting.blocks,Bool.false_eq_true,if_false,Scheduler.active,hit site]
  split <;> first | contradiction | rfl | exact advanceStore w g

theorem retained {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some ins) (ordinary : frameStep ins)
    (run : productive p cfg policy a w = .ok (t,v)) : v.protocols = w.protocols := by
  have eq := frameStore (p := p) (cfg := cfg) (policy := policy) site ordinary w w.protocols
  change productive p cfg policy a w = _ at eq
  rw [run] at eq
  exact congrArg (fun pair : Task × World => pair.2.protocols) (Except.ok.inj eq)

end ViveProofs.Concurrency.Communication
