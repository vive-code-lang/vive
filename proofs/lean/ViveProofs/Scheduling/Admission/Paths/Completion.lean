-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Evaluation
import ViveProofs.Scheduling.Admission.Groups.Duration

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Compiler.Correspondence.Lexical.Borrowed.Program (evaluate_iff sound)

private theorem every {xs : List α} {f : α → Option β} (all : xs.mapM f = some ys) (hit : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => cases hit
  | cons a tail ih =>
    rw [List.mapM_cons] at all
    obtain ⟨b,h,all⟩ := Option.bind_eq_some.mp all
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨b,h⟩
    · obtain ⟨_,found,_⟩ := Option.bind_eq_some.mp all
      exact ih found hit

private theorem together {f : Nat → α → Option β} (xs : List α)
    (all : ∀ i ∈ xs, ∃ n, ∀ k, n ≤ k → ∃ x, f k i = some x) :
    ∃ n, ∀ k, n ≤ k → ∃ ys, xs.mapM (f k) = some ys := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => ⟨[],rfl⟩⟩
  | cons a tail ih =>
    obtain ⟨i,h⟩ := all a List.mem_cons_self
    obtain ⟨j,more⟩ := ih (fun _ mem => all _ (List.mem_cons_of_mem _ mem))
    refine ⟨max i j,fun k bound => ?_⟩
    obtain ⟨y,first⟩ := h k (by omega)
    obtain ⟨ys,rest⟩ := more k (by omega)
    exact ⟨y::ys,by simp [List.mapM_cons,first,rest]⟩

private theorem eventual (src : Source) (a : Terminates (.ok src) name policy ds xs m) :
    ∃ n, ∀ k, n ≤ k → ∃ v, eval src k name policy xs m ds = some v := by
  obtain ⟨v,final,_,eq,h⟩ := a
  cases eq
  obtain ⟨_,_,run⟩ := evaluate_iff.mp h
  obtain ⟨n,enough⟩ := (sound run).enough
  exact ⟨n,fun k bound => ⟨(v,final),congrArg (Option.map Prod.snd) (enough k bound)⟩⟩

/-- Some common evaluation depth suffices for every lexical
    assignment to the qualified launch binders. -/
def Complete (src : Result Frontend) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) :=
  ∃ fuel values, evaluate src fuel name policy xs m = some values

theorem Certificate.complete_iff (c : Certificate src compiled root target nominal) :
    Complete src root policy xs m ↔ c.groups.Total policy xs m := by
  let s := c.groups.original.front
  have ok : expand src root = .ok s := c.groups.original.resolved
  have names : Groups.listed s s.parents = .ok (Groups.keys c.groups.jobs) := c.groups.parsed
  simp only [Complete,evaluate,ok,Except.toOption,bind,Option.some_bind,names]
  constructor
  · rintro ⟨fuel,_,run⟩ j hit
    obtain ⟨y,seen⟩ := every run ((Groups.keys_iff c.groups.jobs).mpr ⟨j,hit,rfl⟩)
    obtain ⟨⟨_,v,last⟩,src_,_⟩ := Option.map_eq_some.mp seen
    exact ⟨v,last,_,c.groups.original.original,evaluate_iff.mpr ⟨fuel,_,src_⟩⟩
  · intro total
    have each : ∀ ds ∈ Groups.subsets (Groups.keys c.groups.jobs), Terminates (.ok s) root policy ds xs m := by
      intro ds member
      obtain ⟨j,hit,rfl⟩ := (Groups.keys_iff _).mp member
      exact ok ▸ total j hit
    obtain ⟨n,all⟩ := together (f := fun k => eval s k root policy xs m) _ (fun j h => eventual s (each j h))
    exact ⟨n,all n (by omega)⟩

end ViveProofs.Scheduling.Admission.Paths
