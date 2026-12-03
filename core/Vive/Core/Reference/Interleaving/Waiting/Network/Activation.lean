-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Serial

/-! Projection of a selected activation. A nonwaiting instruction
    always contributes a control edge, even for a loop back to itself. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Activation World Task)
open Authority (Plan action)

variable {p : Checked} {plan : Plan p} {id : Nat} {a : Activation} {w : World}

private theorem protocol (rows : a.held.1.1 = []) (can : ¬ blocks w.protocols (action cfg a))
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n))
    (ran : Scheduler.runProtocol cfg a w op.model y n = .ok (t,v)) : Follows p a w (.step (.protocol op) y n) t v := by
  obtain ⟨cmd,e,read,move,done_⟩ := (Authority.protocol_iff rows).mp ran
  cases e with
  | wait =>
    apply False.elim
    apply can
    simp only [action,site,read,Except.toOption,Option.map,blocks,move]
  | next b x g =>
    cases done_
    exact List.mem_map.mpr ⟨_,exchanged read move,rfl⟩

private theorem fork (site : a.frame.proc.code[a.frame.pc]! = .step .joinStart y n)
    (ran : Scheduler.active p cfg policy a w = .ok (t,v)) : Follows p a w (.step .joinStart y n) t v := by
  simp only [Scheduler.active,site] at ran
  split at ran
  · rename_i refused
    cases ran
    have cond : (a.frame.proc.decl.body[a.frame.pc]?.getD default).totalFork = false := by
      simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using (Bool.and_eq_true_iff.mp refused).2
    simp [Follows,edges,state,cursor,ordinary,cond]
  · obtain ⟨_,_,rest⟩ := Result.bind_ok ran
    obtain ⟨s,found,rest⟩ := Result.bind_ok rest
    obtain ⟨_,lhs,rest⟩ := Result.bind_ok rest
    obtain ⟨_,rhs,rest⟩ := Result.bind_ok rest
    obtain ⟨l,ls,left⟩ := Result.bind_ok lhs
    obtain ⟨r,rs,right⟩ := Result.bind_ok rhs
    cases left; cases right
    obtain ⟨⟨_,_⟩,part,rest⟩ := Result.bind_ok rest
    cases rest
    have cut := splitReader part
    dsimp only [Machine.frame] at cut
    simp only [Follows,edges]
    apply List.mem_append_right
    simp only [launch,found,Authority.find_proc ls,Authority.find_proc rs,cut,Except.toOption,bind,Option.bind,Option.pure_def]
    exact List.mem_cons_self

theorem active (point : Authority.Point plan id w.protocols d a.frame.proc a.frame.pc a.held)
    (can : ¬ blocks w.protocols (action cfg a)) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    state t v ∈ moves p (signals w.protocols) (cursor (.active a)) := by
  apply runEdges point.member
  cases site : a.frame.proc.code[a.frame.pc]?
  · have fallback : a.frame.proc.code[a.frame.pc]! = .step .joinStart 0 0 := by
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site]; rfl
    rw [fallback]
    exact fork fallback ran
  rename_i ins
  rw [hit site]
  have raw := ran
  simp only [Scheduler.active,hit site] at raw
  split at raw
  · cases Hosted.bank_step raw with
    | @advance tag _ _ _ _ _ _ _ => exact choice (a := a) (w := w) (op := .bank _) rfl tag
  · obtain ⟨_,held,_⟩ := point.state
    exact protocol held.rows can site raw
  · cases raw
    exact choice (a := a) (w := w) (op := .choice) rfl cfg.branch
  · exact fork (hit site) ran
  · rename_i noProt _ noFork
    have inside : Authority.serial ins := by
      unfold Authority.serial
      split
      · exact (noFork _ _ rfl).elim
      · exact (noProt _ _ _ rfl).elim
      · rfl
    exact serial site inside raw

end Vive.Core.Reference.Interleaving.Waiting.Network
