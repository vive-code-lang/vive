-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Certificate
import Vive.Core.Effects.Progress

/-! A decreasing budget for control graphs with acyclic nonwaiting
    transitions. Each edge is charged its source selector period, so
    the bound includes any internal waits preceding that instruction. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (World Task)
open Authority (Ready Plan)
open Runnable (Throughout)

def Cursor.depth : Cursor → Nat
  | .join _ _ _ _ l r => max l.depth r.depth + 1
  | _ => 0

theorem depth_cursor (t : Task) : (cursor t).depth = Waiting.depth t := by
  induction t with
  | active => rfl
  | returned stop => cases stop <;> rfl
  | joining _ _ _ _ _ l r => simp only [Cursor.depth,Waiting.depth,cursor,l,r]

def Decreases (p : Checked) (states : List State) (turns : State → Nat) :=
  ∀ s ∈ states, ∀ u ∈ moves p s.2 s.1, 2^s.1.depth + turns u ≤ turns s

instance (p xs turns) : Decidable (Decreases p xs turns) := by unfold Decreases; infer_instance

structure Budget {p q} (c : Covered p q) where
  turns : State → Nat
  decreases : Decreases p c.states turns

private def estimate (p : Checked) (order : List State) : Std.HashMap State Nat :=
  order.foldl (fun (table : Std.HashMap State Nat) s =>
    let next := moves p s.2 s.1
    let cost := if next.isEmpty then 0 else
      2^s.1.depth + next.foldl (fun n u => max n (table.getD u 0)) 0
    table.insert s cost) {}

/-- Compute the longest cost to a terminal node in reverse topological
    order. Each accepted cost table includes the decreasing-edge proof. -/
def Covered.budget? (c : Covered p q) : Option (Budget c) := do
  let edges := c.states.flatMap fun s => (moves p s.2 s.1).map fun t => (t,s)
  let rank ← Effects.Progress.rank? edges
  let table := estimate p (c.states.mergeSort fun s t => rank.val s ≤ rank.val t)
  let cost := fun s => table.getD s 0
  if h : Decreases p c.states cost then return ⟨cost,h⟩
  none

variable {p : Checked} {q : CheckedProc} {plan : Plan p} {c : Covered p q} {id : Nat} {w : World}

def Budget.fuel (b : Budget c) := b.turns (initial q)

private theorem span (k n o : Nat) (room : k < n) :
    List.range' o n = List.range' o k ++ (o+k) :: List.range' (o+k+1) (n-(k+1)) := by
  rw [← List.range'_succ,show o+k = o+1*k by omega,List.range'_append]
  congr 1; omega

theorem Budget.run (budget : Budget c) (here : state t w ∈ c.states) (ready : Ready plan id w.protocols d q t)
    (valid : (Authority.model id).world w.protocols) (runs : Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (offset fuel : Nat) (enough : budget.turns (state t w) ≤ fuel) :
    ∃ stop held banks v, Schedule.run p cfg policy t w (List.range' offset fuel) = .ok (.returned stop held banks,v) := by
  induction fuel using Nat.strongRecOn generalizing offset t w with
  | ind fuel ih =>
    by_cases live : ongoing t
    · obtain ⟨k,short,same,go,u,v,take⟩ := enabled_within ready runs (c.enabled here ready) offset
      have next := ready.step valid take
      have edge := step ready live take (by simp [go])
      have seen := c.closed _ here _ edge
      have cost := budget.decreases _ here _ edge
      change 2^(cursor t).depth + budget.turns (state u v) ≤ budget.turns (state t w) at cost
      rw [depth_cursor] at cost
      obtain ⟨_,_,again,rest⟩ := runs.next (offset+k)
      cases again.symm.trans take
      obtain ⟨stop,held,banks,last,done_⟩ :=
        ih (fuel-(k+1)) (by omega) seen next.ready next.world rest (offset+k+1) (by omega)
      refine ⟨stop,held,banks,last,?_⟩
      rw [span k fuel offset (by omega),Schedule.run_append,same]
      simp only [bind,Except.bind,Schedule.run,take]
      exact done_
    · cases t <;> try contradiction
      exact ⟨_,_,_,w,Schedule.idle⟩

/-- This fuel bound is independent of the initial values and memory,
    and of the chosen service configuration and allocation policy. -/
theorem Budget.execute {fuel : Nat} (budget : Budget c) (ok : Runnable.Certificate src p q names)
    (runs : Runnable.Progress p cfg policy q args mem Hosted.closed () (fun _ _ => true))
    (enough : budget.fuel ≤ fuel) :
    ∃ out, Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem = .ok out := by
  obtain ⟨start,world⟩ := Authority.start ok.authority q ok.member (Runnable.grants q) ok.fresh args mem 17
  obtain ⟨stop,held,banks,last,ran⟩ := budget.run (t := (Runnable.boot q args mem).1) (w := (Runnable.boot q args mem).2)
    c.start start world runs 0 fuel enough
  rw [← List.range_eq_range'] at ran
  exact ⟨_,Schedule.executed_iff.mpr ⟨stop,held,banks,last,ran,rfl⟩⟩

end Vive.Core.Reference.Interleaving.Waiting.Network
