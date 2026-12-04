-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Order
import ViveProofs.Diagnostics.Debug.Refinement

/-! VC-018. Call pruning retains a subsequence of the input declaration
    list. Refining a bank restore or parallel continuation can change
    the executable code while retaining every body row on the worker. -/
namespace ViveProofs.Diagnostics.Debug.CallPruning
open Vive.Core Optimizer

theorem filtered (run : Calls.reachable g root = .ok out) : Order g.procs out.procs := by
  unfold Calls.reachable at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  cases Except.ok.inj run
  exact Order.ofSublist List.filter_sublist

theorem reachable (run : Calls.reachable g root = .ok out) :
    (declarations out.procs).Sublist (declarations g.procs) := (filtered run).sublist

theorem preserves (done : Calls.refine q possible fresh returns = .ok next) : Rewrite.Preserves q (next.getD q) := by
  unfold Calls.refine at done
  dsimp only at done
  split at done
  · cases done; exact .self
  simp only [pure_bind] at done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done
  · obtain ⟨_,edit,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    exact (Rewrite.Preserves.built _ _ _).trans (.pruned edit)
  · cases done; exact .self

theorem refined (done : Calls.refine q possible fresh returns = .ok next) : (next.getD q).decl = q.decl := (preserves done).decl

theorem ordered (done : Calls.sweep root fresh g fuel = .ok plan) : Order g.procs plan.graph.procs := by
  induction fuel generalizing g with
  | zero =>
    rw [Calls.sweep] at done <;> try simp
    cases done
    exact .refl _
  | succ n ih =>
    rw [Calls.sweep] at done
    obtain ⟨state,loop,done⟩ := Result.bind_ok done
    have same : Order g.procs state.snd.toList := by
      have seq := Order.loop (initial := (⟨false,#[]⟩ : MProd Bool (Array CheckedProc))) MProd.snd (done := loop)
      apply seq
      intro ⟨q,id⟩ acc tr ran
      obtain ⟨next,update,ran⟩ := Result.bind_ok ran
      cases Except.ok.inj ran
      exact ⟨_,next.getD q,rfl,by simp,refined update,Refinement.refined update,(preserves update).graph⟩
    obtain ⟨changed,rows⟩ := state
    dsimp only at done same
    split at done
    · obtain ⟨_,reduces,done⟩ := Result.bind_ok done
      simp only [bind_pure] at done
      exact same.trans ((filtered reduces).trans (ih done))
    · cases done
      exact .refl _

theorem swept (done : Calls.sweep root fresh g fuel = .ok plan) :
    (declarations plan.graph.procs).Sublist (declarations g.procs) := (ordered done).sublist

theorem selected (done : Optimizer.calls g root fresh = .ok plan) : Order g.procs plan.graph.procs := by
  obtain ⟨_,reduces,loop⟩ := Result.bind_ok done
  exact (filtered reduces).trans (ordered loop)

theorem calls (done : Optimizer.calls g root fresh = .ok plan) :
    (declarations plan.graph.procs).Sublist (declarations g.procs) := (selected done).sublist

end ViveProofs.Diagnostics.Debug.CallPruning
