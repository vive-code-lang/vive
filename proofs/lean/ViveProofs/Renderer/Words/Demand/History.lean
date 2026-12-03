-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Transfer

/-! Repeated writes and call restoration preserve the projection
    chosen for a worker by the native storage analysis. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open WordDemand Reference
open Vive.Analysis (Visit)
variable {p : CheckedProc} {bound : StoredWord.Plan p} {mask : Mask} {pc : Nat}

/-- Perform a Core step using the current physical words and
    retain only the storage projection of its destination frame. -/
def StoredStep (mask : Mask) (p : CheckedProc) (policy : RunPolicy) (pc : Nat) (s : Slots) (next : Nat) (t : Slots) :=
  ∃ raw, RawStep p policy pc s next raw ∧ project mask raw = t

private theorem observed (h : Provider.Observed d op s ok t) : WordDemand.reads op = none := by
  cases h <;> rfl

theorem Law.next (h : Law p bound mask) (visit : Visit (RawStep p policy) start pc slots)
    (step : RawStep p policy pc slots next_ out) :
    StoredStep mask p policy pc (project mask slots) next_ (project mask out) := by
  cases step with
  | jump hit => exact ⟨_,.jump hit,project_twice ..⟩
  | denied hit refusal => exact ⟨_,.denied hit refusal,project_twice ..⟩
  | windowRefused hit => exact ⟨_,.windowRefused hit,project_twice ..⟩
  | op hit run =>
    obtain ⟨alt,exec,eq,_,projected⟩ := h.step visit hit run
    exact ⟨_,by rw [←eq]; exact .op hit exec,projected⟩
  | scheduled hit ran =>
    rw [h.unhandled hit (observed ran),full_frame]
    exact ⟨_,.scheduled hit ran,rfl⟩
  | call hit ok returned =>
    rw [h.unhandled hit rfl,full_frame]
    exact ⟨_,.call hit ok returned,rfl⟩

/-- The same PC is reachable with truncation after
    every write, including across mutable call sites. -/
theorem Law.history (h : Law p bound mask) (visit : Visit (RawStep p policy) start pc slots) :
    Visit (StoredStep mask p policy) (project mask start) pc (project mask slots) := by
  induction visit with
  | entry => exact .entry
  | next prev move ih => exact ih.next (h.next prev move)

theorem Law.entry (h : Law p bound mask) (arity : args.size = p.decl.args.length) :
    project mask (entrySlots p args) = entrySlots p args := by
  cases h with
  | full => rw [full_frame]
  | demand c => exact c.entry arity

private theorem restore (h : Law p bound mask) (result : Slots) (pairs : List (Nat × Nat)) (saved : Slots)
    (bounded : ∀ pair ∈ pairs, pair.2 < p.decl.args.length) :
    pairs.foldl (fun (s : Slots) (i,j) => s.set! i (project mask result)[j]!) saved =
      pairs.foldl (fun (s : Slots) (i,j) => s.set! i result[j]!) saved := by
  induction pairs generalizing saved with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨i,j⟩ := pair
    have out := h.returned (slots := result) (bounded (i,j) (.head _))
    have same : (project mask result)[j]! = result[j]! := by
      rw [getElem!_def,getElem!_def,out]
    simp only [List.foldl_cons,same]
    exact ih _ (fun p hp => bounded p (.tail _ hp))

/-- Restoring all actuals on either exit depends only on the
    unprojected formal positions. The list may repeat a caller home. -/
theorem Law.restore (caller : Law p bound mask) (target : Law callee limits other)
    (hit : p.code[pc]? = some (.step (.call name ts args windows) yes no))
    (arity : args.length ≤ callee.decl.args.length) (s result : Slots) :
    restoreArgs (moveArgs (project mask s) args) args (project other result) =
      project mask (restoreArgs (moveArgs s args) args result) := by
  rw [caller.unhandled hit rfl,full_frame,full_frame]
  apply Demand.restore target
  intro pair mem
  exact Nat.lt_of_lt_of_le (List.snd_lt_of_mem_zipIdx mem) arity

end ViveProofs.Renderer.Words.Demand
