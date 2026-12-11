-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Step
import ViveProofs.Concurrency.Communication.Turn
import ViveProofs.Concurrency.Communication.Service.Options
import ViveProofs.Concurrency.Decisions.Frame

/-! For the public service policy, one finite configuration query
    determines both the result and the availability of an instruction. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Vive.Std (Operation)
open Vive.Compiler.Service.Launch (Query Test Flag)
open Authority (action resolve)
open Waiting (blocks)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

export Vive.Compiler.Service.Launch (policy protocol preflight question active)

variable {c d : RunOptions} {a : Activation} {w : World}

private theorem blocked {op : Operation} (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n))
    (h : (protocol op).read c = (protocol op).read d) :
    blocks g (action c a) = blocks g (action d a) := by
  simp only [action,site]
  cases op <;> cases c <;> cases d <;>
    simp only [protocol,Query.read,Query.tests,List.map_cons,List.map_nil,Test.read,Flag.read,List.cons.injEq,and_true] at h
  all_goals try {rcases h with ⟨rfl,rfl,rfl⟩; rfl}
  all_goals subst_vars; try rfl
  cases read : readArg a.frame.slots (.reg ‹Nat›) <;>
    simp only [resolve,read,bind,Except.bind,pure,Except.pure,Except.toOption,Option.map] <;> rfl

private theorem availability (h : (question a m).read c = (question a m).read d) :
    blocks g (action c a) = blocks g (action d a) := by
  unfold action
  split
  · rename_i op y n site
    simp only [question,hit site] at h
    simpa [action,site] using blocked (g := g) site h
  · rfl

theorem agrees (h : (question a w.memory).read c = (question a w.memory).read d) :
    productive p c (policy c admitted) a w = productive p d (policy d admitted) a w := by
  simp only [productive,availability h,active h]

end ViveProofs.Concurrency.Communication.Service
