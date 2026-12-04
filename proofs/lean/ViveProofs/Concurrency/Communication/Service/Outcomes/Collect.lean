-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Priority
import Vive.Compiler.Service.Step

/-!
# Checking an observation predicate for all source orders

A preferred independent action subsumes orders that postpone it.
Otherwise expand every productive worker choice. A terminal state
has to satisfy the observation predicate. An internal wait preserves
the state under the verified grant plan.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Interference.Full (Stock)

variable (x : Input Bool) (cfg : RunOptions)

private def moves (actions : List Choice) :=
  (actions.map (·.take cfg)).filterMap Except.toOption

def inspect (s : Stock) : Option (List Stock) :=
  match final? x s with
  | some true => some []
  | some false => none
  | none => match prefer? x.graph s x.admitted with
    | some next => some [next.val]
    | none => some (moves cfg (choices x.graph s x.admitted))

def layer : List Stock → Option (List Stock)
  | [] => some []
  | s::rest => do
    let head ← inspect x cfg s
    let tail ← layer rest
    return head ++ tail

def check : Nat → List Stock → Bool
  | _,[] => true
  | 0,_ => false
  | n+1,states => (layer x cfg states).any (check n)

variable {x cfg}

theorem checked (ok : inspect x cfg s = some xs) (next : ∀ t ∈ xs, MatchesValue x true t cfg) :
    MatchesValue x true s cfg := by
  unfold inspect at ok
  split at ok
  · exact finished (by assumption)
  · contradiction
  · rename_i none_
    split at ok
    · rename_i vv _
      cases Option.some.inj ok
      exact preferred none_ vv.property (next vv.val (by simp))
    · cases Option.some.inj ok
      refine rest none_ fun k member u ran => next _ ?_
      exact List.mem_filterMap.mpr ⟨.ok u,List.mem_map.mpr ⟨k,member,ran⟩,rfl⟩

private theorem after (ran : layer x cfg states = some xs) (next : ∀ t ∈ xs, MatchesValue x true t cfg) :
    ∀ s ∈ states, MatchesValue x true s cfg := by
  induction states generalizing xs with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨a,first,tail⟩ := Option.bind_eq_some.mp ran
    obtain ⟨b,later,eq⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj eq
    intro t hit
    rcases List.mem_cons.mp hit with rfl | seen
    · exact checked first (fun z h => next z (List.mem_append_left _ h))
    · exact ih later (fun z h => next z (List.mem_append_right _ h)) t seen

theorem includes (ok : check x cfg n states) : ∀ s ∈ states, MatchesValue x true s cfg := by
  induction n generalizing states with
  | zero => cases states <;> simp [check] at *
  | succ n ih =>
    cases states with
    | nil => simp
    | cons a rest =>
      simp only [check] at ok
      cases h : layer x cfg (a::rest) <;> simp [h] at ok
      exact after h (ih ok)

theorem unique (ok : check x cfg n [x.initial]) (permit : Permission (x.source cfg)) (safe : Safe (x.source cfg))
    (ran : (x.source cfg).run ts = .ok (.returned stop held banks,w)) :
    x.observe (Scheduler.report stop held banks w) := by
  exact includes ok x.initial (by simp) safe (permit.path ran) rfl

def questions (x : Input Bool) (s : Stock) :=
  if (final? x s).isSome || (prefer? x.graph s x.admitted).isSome then []
  else (choices x.graph s x.admitted).flatMap (·.query.tests)

theorem same (ready : Launch.Ready scope (questions x s)) (ok : scope.has cfg) :
    inspect x cfg s = inspect x scope.value s := by
  unfold inspect
  cases hit : final? x s
  · cases pref : prefer? x.graph s x.admitted <;> simp only [pref]
    have all : Launch.Ready scope ((choices x.graph s x.admitted).flatMap (·.query.tests)) := by
      simpa [questions,hit,pref] using ready
    unfold moves
    apply congrArg some
    apply congrArg (List.filterMap Except.toOption)
    apply List.map_congr_left
    intro k mem
    have known : Launch.Ready scope k.query.tests := fun test used => all test (List.mem_flatMap.mpr ⟨k,mem,used⟩)
    rw [k.agrees (Launch.Query.answer known ok)]
  · rename_i b
    cases b <;> rfl

end ViveProofs.Concurrency.Communication.Service.Outcomes
