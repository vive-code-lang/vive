-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Packed
import ViveProofs.Inference.Templates.Slots

/-! Public preflight checks the lexical call head and its authored
    arity. A conversion names the binder or a declared domain.
    A local annotation names the binder or a closed scalar. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Definitions)
open Vive.Core.IR (LaneOp)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

theorem domain (env : TypeEnv) (n : String) : (env.domain (env.asType n)).isSome = true ↔ n ∈ env.domains := by
  by_cases hit : n ∈ env.domains
  · simp [TypeEnv.asType, declared hit, TypeEnv.domain, hit]
  have miss : env.domains[n]? = none := by simpa using hit
  unfold TypeEnv.asType
  split
  · simp [TypeEnv.domain,hit]
  · split <;> simp [TypeEnv.domain,hit]

def Conversion (env : TypeEnv) (binder : String) (head : Token) := head.text = binder ∨ head.text ∈ env.domains

def Primitive (env : TypeEnv) (defs : Definitions) (head : Token) (op : LaneOp) :=
  Lanes.parse? head = some op ∧ head.text ∉ defs ∧ head.text ∉ env.signatures ∧ env.isRecord (env.asType head.text) = false

theorem primitive_iff (env : TypeEnv) (defs : Definitions) (head : Token) (op : LaneOp) :
    Elaboration.Templates.lane? env defs.contains head = some op ↔ Primitive env defs head op := by
  rw [intrinsic_target]
  simp [Primitive, Std.HashMap.mem_iff_contains]

def Applicable (env : TypeEnv) (defs : Definitions) (b : String) (head : Token) (args : Array Expr) :=
  (Conversion env b head ∧ args.size = 1) ∨
    (¬Conversion env b head ∧ ((∃ op, Primitive env defs head op ∧ Packed op args) ∨
      ∃ fn, defs[head.text]? = some fn ∧ args.size = fn.params.size))

theorem head_iff (env : TypeEnv) (defs : Definitions) (path b : String) (head : Token) (args : Array Expr) :
    Elaboration.Templates.checkHead env defs path b head args = .ok () ↔ Applicable env defs b head args := by
  unfold Elaboration.Templates.checkHead Applicable
  have guard : (head.text == b || (env.domain (env.asType head.text)).isSome) = true ↔ Conversion env b head := by
    simp [Conversion,domain]
  simp only [← guard, ← primitive_iff]
  by_cases converts : (head.text == b || (env.domain (env.asType head.text)).isSome) = true
  · simp only [converts, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    by_cases arity : args.size = 1 <;> simp [arity,pure_ok,failAt]
  simp only [converts, false_and, false_or, not_false_eq_true, true_and, ↓reduceIte]
  cases lane : Elaboration.Templates.lane? env defs.contains head with
  | some op =>
    have prim := (primitive_iff ..).mp lane
    have miss : defs[head.text]? = none := by simpa using prim.2.1
    simp [validate_iff,miss]
  | none =>
    cases named : defs[head.text]? with
    | none => simp [failAt]
    | some fn =>
      by_cases arity : fn.params.size = args.size
      · simp [arity,pure_ok]
      · simp [arity,Ne.symm arity,failAt]

def Annotation (env : TypeEnv) (b : String) (t : Token) := t.text = b ∨ env.isScalar (env.annotation t.text) = true

private theorem valid (h : env.isScalar ty) (path : String) (site : Site) :
    validateType env path site ty = .ok () := by
  cases ty <;> simp [TypeEnv.isScalar,TypeEnv.domain] at h
  exact (show ScalarName _ _ from h).valid _ _

theorem annotation_iff (env : TypeEnv) (path b : String) (t : Token) :
    Elaboration.Templates.annotation env path b t = .ok () ↔ Annotation env b t := by
  unfold Elaboration.Templates.annotation Annotation
  by_cases bind : t.text = b
  · simp [bind,pure_ok]
  by_cases scalar_ : env.isScalar (env.annotation t.text) = true
  · simp [bind,scalar_,valid scalar_,Bind.bind,Except.bind,pure,Except.pure]
  · simp [bind,scalar_,bind_ok,failAt]

end ViveProofs.Inference.Templates.Lexical
