-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Arguments

/-! Declared procedures use the positional list of
    argument types from the current ground table. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem resolves (no : constructor? env t.text = none) : (callRules env allowed).Resolves t :=
  fun h => procedure_iff (by rw [resolve,no]; exact h)

theorem invokes {t : Token} {f : Signature} (ctx : Context env allowed q) (no : constructor? env t.text = none) (found : q.signatures[t.text]? = some f)
    (plain : ∀ slot ∈ f.params, Copyable q slot.2.1)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call t args) q.path) (invoke t args f q) :=
  (callRules env allowed).invokes (resolves no) ctx found plain recur

theorem procedure_core (ctx : Context env allowed q) (available : Procedure env allowed t) (expected : Option Var)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call t args) q.path) (expressionCore (.call t args) expected q) :=
  (callRules env allowed).procedure_core (resolves available.2) ctx available expected recur

end ViveProofs.Inference.Bodies.Records
