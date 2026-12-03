-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Opening
import ViveProofs.Concurrency.Communication.Protocol

/-! # The first channel interaction

    With an open sender and an empty queue, a blocking receive
    has no productive transition. A frame-only turn preserves
    the queue while it advances the control projection. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Opening
open Agreement.Opening
open Waiting.Network (signals cursor state)
open Authority (Ready)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Runtime.Service (RunOptions)

variable {p : Checked} {cfg : RunOptions} {w : World} {a : Activation} {plan : Authority.Plan p} {id : Nat}

private theorem empty_recv (io : cfg.channelIO = true) (fresh : clear w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.recvWord true i)) y n))
    (rows : a.held.1.1 = []) (ran : productive p cfg policy a w = .ok out) : False := by
  obtain ⟨_,ok,x,g,read,step,_⟩ := (occurs rows site).mp ran
  cases read
  obtain ⟨next,_,_⟩ := Waiting.Network.left step
  change (Vive.Link.runtime Vive.System.runtime (Vive.Channel.runtime 1)).prim (.inr (.recv true .word)) a.held.1 w.protocols.1 (Authority.event cfg).1 = some (.next ok x.1 g.1) at next
  obtain ⟨recv,_,_⟩ := Waiting.Network.right next
  obtain ⟨ends,queue⟩ := Bool.and_eq_true_iff.mp fresh
  simp [Vive.Channel.runtime,Vive.Channel.raw,Authority.event,io,List.isEmpty_iff.mp queue,ends] at recv
  cases recv.2

private theorem unchanged (seen : Authority.Seen none g h) : g = h := by cases seen; rfl

def Arrives (p : Checked) (w : World) (t : Task) (v : World) (u : Task) :=
  ∃ b, (b,state u v) ∈ Agreement.Opening.advance p (signals w.protocols) (cursor t) ∧ (b = true → clear v.protocols)

theorem advances (io : cfg.channelIO = true) (fresh : clear w.protocols)
    (h : Ready plan id w.protocols d q (.active a)) (valid : (Authority.model id).world w.protocols)
    (ran : productive p cfg policy a w = .ok (u,v)) : Arrives p w (.active a) v u := by
  obtain ⟨move,can⟩ := step_iff.mp (show Scheduler.visit (productive p cfg policy) 0 w (.active a) = .ok (u,v) from ran)
  have seen := (h.step valid move).seen
  cases h with
  | active ks point =>
    have moves := Waiting.Network.active point can move
    have intro_ : ∀ {b}, first a.frame.proc.code[a.frame.pc]? = some b → (b = true → clear v.protocols) → Arrives p w (.active a) v u := by
      intro b eq ok
      refine ⟨b,?_,ok⟩
      simp only [cursor,Agreement.Opening.advance]
      apply List.mem_flatMap.mpr
      refine ⟨a.frame.proc,Waiting.Network.listed point.member,?_⟩
      rw [eq]
      exact List.mem_flatMap.mpr ⟨b,List.mem_cons_self,List.mem_map.mpr ⟨_,moves,rfl⟩⟩
    have label : ∀ s : Option Instr, a.frame.proc.code[a.frame.pc]? = s →
        (∃ b, first s = some b ∧ (b = true → clear v.protocols)) := by
      intro result site
      unfold first
      split
      · obtain ⟨_,grant,_⟩ := point.state
        exact (empty_recv io fresh site grant.rows ran).elim
      · exact ⟨false,rfl,fun h => by contradiction⟩
      · have off : Authority.selected cfg 0 (.active a) = none := by
          simp only [Authority.selected,Authority.action,site]
        rw [off] at seen
        exact ⟨true,rfl,fun _ => (unchanged seen) ▸ fresh⟩
    obtain ⟨_,ok,cl⟩ := label _ rfl
    exact intro_ ok cl

end Opening

end ViveProofs.Concurrency.Communication
