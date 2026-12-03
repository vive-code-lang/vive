-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Fair
import Vive.Core.Reference.Interleaving.Waiting.Network.Budget

/-! Acyclic control progress also implies completion for any recurrent
    selector. Waiting can take arbitrarily many ticks between productive
    instructions, so the result is an existential prefix length. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Task World)
open Authority (Ready Plan)

variable {p : Checked} {q : CheckedProc} {plan : Plan p} {c : Covered p q} {id : Nat} {w : World}

private theorem finish (budget : Budget c) (fair : Recurrent turn) (here : state t w ∈ c.states)
    (ready : Ready plan id w.protocols d q t) (valid : (Authority.model id).world w.protocols)
    (runs : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (offset value : Nat) (enough : budget.turns (state t w) ≤ value) :
    ∃ n stop held banks v, Schedule.run p cfg policy t w ((List.range' offset n).map turn) = .ok (.returned stop held banks,v) := by
  induction value using Nat.strongRecOn generalizing offset t w with
  | ind value ih =>
    by_cases live : ongoing t
    · obtain ⟨k,same,go⟩ := fair.serves (policy := policy) ready (c.enabled (cfg := cfg) here ready) offset
      obtain ⟨u,v,take,rest⟩ := runs.next (turn (offset+k))
      have edge := step ready live take (by simp [go])
      have cost := budget.decreases _ here _ edge
      have pos : 0 < 2^(state t w).1.depth := Nat.pow_pos (by decide)
      have less : budget.turns (state u v) < value := by omega
      have next := ready.step valid take
      obtain ⟨n,stop,held,banks,last,done_⟩ := ih _ less (c.closed _ here _ edge)
        next.ready next.world rest (offset+k+1) (Nat.le_refl _)
      refine ⟨k+(n+1),stop,held,banks,last,?_⟩
      have range := (List.range'_append (s := offset) (m := k) (n := n+1) (step := 1)).symm
      simp only [Nat.one_mul,List.range'_succ] at range
      rw [range,List.map_append,List.map_cons,Schedule.run_append,same]
      simp only [bind,Except.bind,Schedule.run,take]
      exact done_
    · cases t <;> try contradiction
      exact ⟨0,_,_,_,w,rfl⟩

theorem Budget.fair (budget : Budget c) (ok : Runnable.Certificate src p q names)
    (runs : Runnable.Progress p cfg policy q args mem Hosted.closed () (fun _ _ => true)) (fair : Recurrent turn) :
    let boot := Runnable.boot q args mem
    ∃ n stop held banks v, Schedule.run p cfg policy boot.1 boot.2 ((List.range n).map turn) = .ok (.returned stop held banks,v) := by
  obtain ⟨start,world⟩ := Authority.start ok.authority q ok.member (Runnable.grants q) ok.fresh args mem 17
  have enough := finish budget fair (t := (Runnable.boot q args mem).1) (w := (Runnable.boot q args mem).2)
    c.start start world runs 0 budget.fuel (Nat.le_refl _)
  simpa only [List.range_eq_range'] using enough

end Vive.Core.Reference.Interleaving.Waiting.Network
