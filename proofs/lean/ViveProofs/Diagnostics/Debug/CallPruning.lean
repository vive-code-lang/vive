-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Rewrite

/-! VC-018. Call pruning retains a subsequence of the input declaration
    list. Refining a bank restore or parallel continuation can change
    the executable code while retaining every body row on the worker. -/
namespace ViveProofs.Diagnostics.Debug.CallPruning
open Vive.Core Optimizer

def declarations (xs : List CheckedProc) := xs.map (·.decl)

theorem reachable (run : Calls.reachable g root = .ok out) :
    (declarations out.procs).Sublist (declarations g.procs) := by
  unfold Calls.reachable at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  cases Except.ok.inj run
  exact (List.filter_sublist).map _

theorem refined (done : Calls.refine q possible fresh returns = .ok next) : (next.getD q).decl = q.decl := by
  unfold Calls.refine at done
  dsimp only at done
  split at done
  · cases done; rfl
  simp only [pure_bind] at done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done
  · obtain ⟨_,edit,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    have same := Rewrite.pruned edit
    exact same
  · cases done; rfl

private theorem appended {σ : Type} {initial final : σ} (view : σ → Array CheckedProc)
    {step : CheckedProc × Nat → σ → Result (ForInStep σ)}
    (keep : ∀ x acc tr, step x acc = .ok tr → ∃ y, tr = .yield y ∧
      declarations (view y).toList = declarations (view acc).toList ++ [x.1.decl])
    {xs : List CheckedProc} {i : Nat} (done : forIn (xs.zipIdx i) initial step = .ok final) :
    declarations (view final).toList = declarations (view initial).toList ++ declarations xs := by
  induction xs generalizing initial i with
  | nil => cases done; simp [declarations]
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.forIn_cons] at done
    obtain ⟨_,first,tail⟩ := Result.bind_ok done
    obtain ⟨_,rfl,same⟩ := keep _ _ _ first
    rw [ih tail,same]
    simp [declarations]

theorem swept (done : Calls.sweep root fresh g fuel = .ok plan) :
    (declarations plan.graph.procs).Sublist (declarations g.procs) := by
  induction fuel generalizing g with
  | zero =>
    rw [Calls.sweep] at done <;> try simp
    cases done
    exact .refl _
  | succ n ih =>
    rw [Calls.sweep] at done
    obtain ⟨state,loop,done⟩ := Result.bind_ok done
    have same : declarations state.snd.toList = declarations g.procs := by
      have seq := appended (initial := (⟨false,#[]⟩ : MProd Bool (Array CheckedProc))) MProd.snd (done := loop)
      apply seq
      intro ⟨q,id⟩ acc tr ran
      obtain ⟨next,update,ran⟩ := Result.bind_ok ran
      cases Except.ok.inj ran
      exact ⟨_,rfl,by simp [declarations,refined update]⟩
    obtain ⟨changed,rows⟩ := state
    dsimp only at done same
    split at done
    · obtain ⟨_,reduces,done⟩ := Result.bind_ok done
      simp only [bind_pure] at done
      have kept := (ih done).trans (reachable reduces)
      rw [← same]
      exact kept
    · cases done
      exact .refl _

theorem calls (done : Optimizer.calls g root fresh = .ok plan) :
    (declarations plan.graph.procs).Sublist (declarations g.procs) := by
  obtain ⟨_,reduces,loop⟩ := Result.bind_ok done
  exact (swept loop).trans (reachable reduces)

end ViveProofs.Diagnostics.Debug.CallPruning
