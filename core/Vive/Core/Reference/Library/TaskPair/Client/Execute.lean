-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Client.Returned

/-! From a complete hosted invocation of the public scalar
    client, derive its result, intermediate pair receipt,
    and final registry and memory. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Dialogue (Env)
open Dialogue.Stages (bind first Runs)
open Interleaving.CallTree (Returned Waiting projectedOracle)
open Interleaving.Hosted (Driver)
open Cancellation (Registry)
variable {d : Driver σ} {load : σ → Registry} (s : Plan p q)
  (given : TaskPair.Contract p (projectedOracle d load))
include given

theorem Plan.returned (actual : Returned d load p policy q (args w) m base out k) :
    Post s base m w (.returned out.ok out.slots) out.mem k := by
  let e := Env.initial (args w) m policy
  have run : executes d load p q policy (first q (input 0)) e base (.returned out.ok out.slots) out.mem k := by
    unfold executes Runs
    rw [Dialogue.Stages.entered s.clear]
    exact actual.caller s.straight
  obtain ⟨resp,l,sent,resume_⟩ := s.opened.responds run
  obtain ⟨memory,choose⟩ := s.methods.createReply given sent
  cases choose with
  | inl failed =>
    obtain ⟨no,layout,kept⟩ := failed
    have refused := resume_ unused rfl layout
    rw [no] at refused
    obtain ⟨_,exit,prefix_,mem,last⟩ := s.refused refused
    exact ⟨mem.trans memory,last.trans kept,false,args w,⟨_,exit,prefix_⟩,.refused⟩
  | inr made =>
    obtain ⟨key,yes,shape,fresh,state⟩ := made
    have ready : Ready (bind e resp) 0 key w := ⟨shape,rfl⟩
    have created := resume_ (available 0) rfl (ready.available.symm ▸ shape)
    rw [yes,state] at created
    have post := s.created given ready fresh created
    rwa [show (bind e resp).mem = m from memory] at post

theorem Plan.executed {root : Scheduler.Activation} (wait : Waiting d load)
    (stack : root.stack = []) (frame : root.frame = Machine.frame q (args input_))
    (run : Interleaving.Hosted.run d p cfg policy (.active root) (world,h) ticks admit =
      .ok (.returned (.returned ok out) grants banks,v,k)) :
    Post s (load h) world.memory input_ (.returned ok out) v.memory (load k) :=
  s.returned given (Interleaving.CallTree.hosted wait stack frame run)

end Vive.Core.Reference.Library.TaskPair.Client
