-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.State

/-! An enclosed discovery scan returns its type forest and
    deferred edges to the caller and restores the lexical
    variables visible before the scan. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot Discover)
open Discovery (width)

def outer (base z : Snapshot old) := {z with locals := base.locals}

theorem scope_eq (action : Discover old Unit) (q : Snapshot old) :
    (PrivateInputs.scope action q).2 = outer q (action q).2 := rfl

theorem Progress.outer (step : Progress plan q z) (init : Input plan q) : Progress plan q (Replacements.outer q z) := by
  obtain ⟨h,lang,sz,who,queue,keep,proj⟩ := step
  refine ⟨⟨h.bounds,h.headers,?_,h.edges,h.heads⟩,lang,sz,who,queue,keep,proj⟩
  exact fun k i m => Nat.lt_of_lt_of_le (init.locals k i m) sz

theorem Progress.view_outer (h : Progress plan q z) : view (Replacements.outer q z) = view q :=
  Replacements.same h.language rfl

theorem Trace.restore (h : Trace plan q z σ v p) (base : Start plan q σ w) :
    Trace plan q (outer q z) σ w p := by
  obtain ⟨τ,e,_⟩ := h.build
  have u : Extension q (outer q z) σ τ := ⟨e.satisfies,e.agreement⟩
  exact ⟨h.progress.outer base.input,⟨τ,u,u.places base.input h.progress.view_outer base.places⟩,h.reflect⟩

def ScopedLaw (plan : Conversions.Heads) (q : PrivateInputs.Data) (w : World) (c : Blocks.Config) (out : Var) (xs : Array Stmt) (flag : Bool) :=
  fun τ => ∃ v ks ds, Conversions.Scripts.Block plan.target {c with result := τ out} (view q τ w) xs.toList flag v ks ds

def enclosed (xs : Array Stmt) (out : Var) (q : Snapshot old) := (PrivateInputs.scope (PrivateInputs.scan xs out) q).2

theorem enters {q : Snapshot old} {parent : World} (go : Block plan xs) (base : Start plan q σ parent)
    (ctx : Entry plan q σ w c i) (body : Conversions.Scripts.Block plan.target c w xs.toList flag v ks ds) :
    let z := enclosed xs i q
    Trace plan q z σ parent (ScopedLaw plan q w c i xs flag) ∧ view z = view q := by
  have b := go ctx body
  have p := b.restore base
  exact ⟨p.congr (fun _ ⟨ks,ds,h⟩ => ⟨_,ks,ds,h⟩),b.progress.view_outer⟩

end ViveProofs.Inference.Bodies.Replacements
