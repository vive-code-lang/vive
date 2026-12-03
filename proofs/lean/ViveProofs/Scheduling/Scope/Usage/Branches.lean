-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Iteration
import ViveProofs.Scheduling.Scope.Branches

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads)
open Scope (Consulted)

private theorem nested (rule : Controls p act) (ran : Reads (Elaboration.nested act) s flag t) :
    Follows true p s t ∧ (continues p → flag = false) := by
  simp [Elaboration.nested,and_assoc,-Bool.exists_bool] at ran
  obtain ⟨_,_,got,rfl,rfl⟩ := ran
  obtain ⟨⟨h,flow⟩,flag⟩ := rule _ _ _ got
  exact ⟨⟨⟨h.depth,fun _ => rfl⟩,flow⟩,flag⟩

variable {α : Type} {action : α → Solve Bool} {paths : α → Paths} {arm : α}

private theorem examined (h : Consulted action before arms prior s final t)
    (check : ∀ x ∈ arms, Controls (paths x) (action x)) : Frame true s t ∧
    ∀ x ∈ arms, ∃ a b, Frame true s a ∧ a.pending = before ∧ Follows true (paths x) a b ∧
      (continues (paths x) → ∃ q, final = some q ∧ Scope.Same b.pending q) := by
  induction h with
  | nil => exact ⟨.refl,by simp⟩
  | @transfer x start post xs prior final t run tail ih =>
    obtain ⟨one,no⟩ := nested (check _ (.head _)) run
    obtain ⟨last,seen⟩ := ih (fun x hx => check x (.tail _ hx))
    have frame : Frame true start post := ⟨one.frame.depth,one.frame.names⟩
    refine ⟨frame.trans last,fun a mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨{start with pending := before},_,⟨rfl,fun _ => rfl⟩,rfl,one,fun go => by cases no go⟩
    · obtain ⟨_,_,mid,info⟩ := seen _ mem
      exact ⟨_,_,frame.trans mid,info⟩
  | @next x start post prior xs final t run _ tail ih =>
    obtain ⟨one,_⟩ := nested (check _ (.head _)) run
    obtain ⟨last,seen⟩ := ih (fun x hx => check x (.tail _ hx))
    have frame : Frame true start post := ⟨one.frame.depth,one.frame.names⟩
    refine ⟨frame.trans last,fun a mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨{start with pending := before},_,⟨rfl,fun _ => rfl⟩,rfl,one,fun _ => tail.retains rfl⟩
    · obtain ⟨_,_,mid,info⟩ := seen _ mem
      exact ⟨_,_,frame.trans mid,info⟩

/-- Inspect every arm from the same starting obligations. Only a
    continuing arm needs to agree with the next statement's set. -/
theorem branches {arms : Array α} (forms : ∀ x ∈ arms, Controls (paths x) (action x))
    (ok : Reads (Elaboration.branches site arms action) s terminal t) :
    Follows true (choice (arms.toList.map paths)) s t ∧
      (continues (choice (arms.toList.map paths)) → terminal = false) := by
  obtain ⟨keys,last,run,rfl,rfl⟩ := consulted ok
  obtain ⟨depth,seen⟩ := examined run (fun x mem => forms x (Array.mem_toList_iff.mp mem))
  refine ⟨⟨⟨depth.depth,depth.names⟩,fun at_ => ?_⟩,?_⟩
  · apply Balanced.choice
    intro path mem
    obtain ⟨arm,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,b,start,pending,law,end_⟩ := seen _ hit
    have read := law.history (start.inside ▸ at_)
    rw [←start.access,show owed a = owed s from owed_eq (by rw [pending]; intro _; rfl)] at read
    apply read.finish
    intro continued
    obtain ⟨_,rfl,same⟩ := end_ continued
    exact owed_eq same
  · rintro ⟨trace,path,mem,yes⟩
    obtain ⟨arm,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,_,after⟩ := seen _ hit
    obtain ⟨_,rfl,_⟩ := after ⟨_,yes⟩
    rfl

theorem Checks.controls (h : Checks p act false) (always : Yields (· = false) act) : Controls p act :=
  fun _ _ _ ok => ⟨h.success ok,fun _ => always.success ok⟩

theorem branches_checks {arms : Array α} (forms : ∀ x ∈ arms, Controls (paths x) (action x)) :
    Checks (choice (arms.toList.map paths)) (Elaboration.branches site arms action) := ⟨fun ok => (branches forms ok).1⟩

end ViveProofs.Scheduling.Scope.Usage
