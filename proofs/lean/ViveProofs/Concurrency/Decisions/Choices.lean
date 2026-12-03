-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Decisions.Frame
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! List the possible visits to an actual work tree. Each occurrence
    carries the policy question of the selected worker. Collecting a
    join and propagating a fault produce a single fixed choice. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

open Scheduler (Task World visit)
open Vive.Compiler.Correspondence.Scheduling (Branch)

structure Choice (α : Type) where
  query : Question
  take : RunPolicy → α
  agrees : ∀ {p q}, query.answer p = query.answer q → take p = take q

def Choice.single (v : α) : Choice α := ⟨.fixed,fun _ => v,fun _ => rfl⟩
def Choice.map (f : α → β) (c : Choice α) : Choice β := ⟨c.query,fun p => f (c.take p),fun h => congrArg f (c.agrees h)⟩

private abbrev Act σ := Scheduler.Activation → σ → Choice (Result (Task × σ))
private def select (f : Act σ) (p : RunPolicy) := fun a m => (f a m).take p

def visits (f : Act σ) (m : σ) : Task → List (Choice (Result (Task × σ)))
  | .active a => [f a m]
  | .returned s h b => [.single (.ok (.returned s h b,m))]
  | .joining a s c l r =>
    let both := Scheduler.Task.joining a s c l r
    match l,r with
    | .returned (.fault _) ..,_ | _,.returned (.fault _) ..
    | .returned (.returned ..) ..,.returned (.returned ..) .. =>
      [.single (visit (select f {}) 0 m both)]
    | _,_ =>
      let left := if l matches .returned .. then [] else
        (visits f m l).map (Choice.map (Except.map (Branch.nest ⟨a,s,c,.left,r⟩)))
      let right := if r matches .returned .. then [] else
        (visits f m r).map (Choice.map (Except.map (Branch.nest ⟨a,s,c,.right,l⟩)))
      left ++ right

theorem visits_cover (f : Act σ) (m : σ) (t : Task) (i : Nat) :
    ∃ k ∈ visits f m t, ∀ p, visit (select f p) i m t = k.take p := by
  induction t generalizing i with
  | active | returned => exact ⟨_,List.mem_cons_self,fun _ => rfl⟩
  | joining a s c l r il ir =>
    obtain ⟨x,left,lrun⟩ := il (i/2)
    obtain ⟨y,right,rrun⟩ := ir (i/2)
    rw [visits.eq_def]
    cases l
    case' returned ls _ _ => cases ls
    all_goals
      cases r
      case' returned rs _ _ => cases rs
    all_goals dsimp only
    all_goals try exact ⟨_,List.mem_cons_self,fun _ => rfl⟩
    all_goals
      by_cases even : i % 2 = 0 <;>
        simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals first
      | (refine ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,left,rfl⟩),fun p => ?_⟩
         rw [visit.eq_def]
         simp only [beq_iff_eq,even,Bool.false_eq_true,ite_false,ite_true,lrun,Choice.map]
         cases x.take p <;> rfl)
      | (refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,right,rfl⟩),fun p => ?_⟩
         rw [visit.eq_def]
         simp only [beq_iff_eq,even,Bool.false_eq_true,ite_false,ite_true,rrun,Choice.map]
         cases y.take p <;> rfl)

private def worker (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) : Act World := fun a w =>
  ⟨question a.frame w.memory,fun p => Scheduler.active g cfg p a w,fun h => active h⟩

def choices (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) (t : Task) (w : World) := visits (worker g cfg) w t

theorem covers (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) (t : Task) (w : World) (i : Nat) :
    ∃ k ∈ choices g cfg t w, ∀ p, Scheduler.step g cfg p i w t = k.take p := visits_cover (worker g cfg) w t i

end ViveProofs.Concurrency.Decisions
