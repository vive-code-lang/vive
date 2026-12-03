-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Contracts
import ViveProofs.Inference.Traversal

/-! Equations for the production expression reader when a name or
    call head is selected by the surrounding lexical environment. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

theorem state_bind (x : StateM δ α) (f : α → StateM δ β) (s : δ) :
    ((x >>= f) s) = f (x s).1 (x s).2 := rfl

theorem state_pure (x : α) (s : δ) : (pure x : StateM δ α) s = (x, s) := rfl

theorem state_get (s : δ) : (get : StateM δ δ) s = (s, s) := rfl

theorem probe_name {q : Snapshot old} (found : q.locals[t.text]? = some i) :
    probe (.name t) expected defer q = attach i expected q := by
  simp only [probe.eq_1, state_bind, state_get, found, state_pure]

def ask (expected : Option Var) : Discover old (Option Ty) :=
  match expected with
  | some i => observe i
  | none => pure none

theorem ask_keeps {q : Snapshot old} (b : bounded q) (expected : Option Var) :
    Establishes q (ask expected q).2 (fun _ => True) ∧ (ask expected q).2.locals = q.locals := by
  cases expected with
  | none => exact ⟨Establishes.trivial b, rfl⟩
  | some i => exact observe_keeps b i

def procArg (a : Expr) (p : Formal) : Discover old Unit :=
  discard (probe a (some p.2.1) true)

def procArgs (args : Array Expr) (f : Signature) : Discover old Unit := do
  for a in args, (_,v,_) in f.params do discard <| probe a (some v) true

theorem procArgs_sequence (args : Array Expr) (f : Signature) :
    procArgs (old := old) args f = sequence (fun p => procArg p.1 p.2) (args.toList.zip f.params.toList) := by
  rw [← pairs_sequence]
  unfold procArgs pairs
  dsimp only
  congr 2
  funext a s
  cases h : Stream.next? s with
  | none => rfl
  | some p => rcases p with ⟨⟨_,_,_⟩,_⟩; rfl

theorem probe_procedure {q : Snapshot old} (single : Unambiguous (language q) name)
    (head : Calls.Named (language q).calls name (.procedure f)) (expected : Option Var) (defer : Bool) :
    probe (.call name args) expected defer q =
      attach f.result expected (procArgs args f (ask expected q).2).2 := by
  let z := (ask expected q).2
  have lang : language z = language q := by cases expected <;> rfl
  have direct : z.tags.contains name.tagName = false := by
    change (language z).tags.contains _ = _
    rw [lang]
    exact single.immediate
  have select : ((Calls.Scope.mk z.types none z.templates z.signatures).select (ask expected q).1 name).val =
      .procedure f := by
    change ((language z).calls.select _ _).val = _
    rw [lang]
    exact single.target head _
  cases expected with
  | none =>
    dsimp only [z, ask, state_pure] at direct select
    simp only [probe.eq_5, state_bind, state_get, direct, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      state_pure, select]
    rfl
  | some i =>
    dsimp only [z, ask] at direct select
    simp only [probe.eq_4, state_bind, state_get, direct, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      state_pure, select]
    rfl

end ViveProofs.Inference.Discovery
