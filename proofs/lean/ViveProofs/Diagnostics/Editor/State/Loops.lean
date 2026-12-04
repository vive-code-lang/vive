-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Surface

/-! Projection of the input document through editor index construction. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

theorem fixed {f : α → σ → Id (ForInStep σ)} (g : σ → β)
    (stay : ∀ a s, g (f a s).run.value = g s) (xs : List α) (start : σ) :
    g (forIn xs start f).run = g start := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    have eq := stay a start
    rw [List.forIn_cons]
    cases r : f a start with
    | done s => rw [r] at eq; exact eq
    | yield s => rw [r] at eq; exact (ih _).trans eq

theorem preserves {f : α → σ → Id (ForInStep σ)} {xs : List α} (P : σ → Prop) (prior : P start)
    (step : ∀ a ∈ xs, ∀ s, P s → P (f a s).run.value) : P (forIn xs start f).run := by
  induction xs generalizing start with
  | nil => exact prior
  | cons x xs ih =>
    have go := step x List.mem_cons_self _ prior
    rw [List.forIn_cons]
    cases h : f x start with
    | done b => rw [h] at go; exact go
    | yield b => rw [h] at go; exact ih go (fun y mem => step y (List.mem_cons_of_mem _ mem))

theorem retaining {f : α → σ → Id (ForInStep σ)} {xs : List α} (g : σ → β)
    (stay : ∀ a s, g (f a s).run.value = g s) (root : g start = target) : g (forIn xs start f).run = target :=
  (fixed g stay xs start).trans root

theorem kept {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, (f a s).run.value.doc = s.doc) :
    Index.doc (forIn xs start f) = start.doc :=
  fixed Index.doc stay xs start

@[simp] theorem added (idx : Index) : (idx.add key sym).doc = idx.doc := rfl

@[simp] theorem bound (idx : Index) : (idx.bind sym scope).doc = idx.doc := rfl

@[simp] theorem noted (idx : Index) : (idx.noteBody raw).doc = idx.doc := by
  unfold Index.noteBody; repeat' first | rfl | split

theorem retained {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, (f a s).run.value.doc = s.doc)
    (root : start.doc = doc) : Index.doc (forIn xs start f) = doc :=
  (kept stay).trans root

macro "index_loops" : tactic =>
  `(tactic| simp only [bind,pure,Id.instMonad,Id.run,←Array.forIn_toList,Std.HashMap.forIn_eq_forIn_toList])

end State

end ViveProofs.Diagnostics.Editor
