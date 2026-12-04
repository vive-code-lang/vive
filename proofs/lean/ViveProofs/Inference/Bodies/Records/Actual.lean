-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Context

/-! An ordinary procedure argument contributes the
    expected-type equation and the obligations of its
    record expression. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Typed.admits (h : Typed env path w e t ds) (req : Option Ty) : admits e req w.locals := by
  cases req <;> cases h <;> simp [Bodies.admits, *]

abbrev Required (env : TypeEnv) (e : Expr) (path : String) : Rule (World × Ty) Unit := fun g _ => Typed env path g.1 e g.2

def callRules (env : TypeEnv) (allowed : Token → Prop) : CallRules (Procedure env allowed) where
  supports := Context env allowed
  basic := Context.basic
  after := Context.after
  term := typing env
  actuals := Args env
  admissible := fun h => Typed.admits h
  empty := nil
  cons := cons
  length := Args.length

theorem store (check : InContext a (typing env a) (basis env allowed)) (start : Context env allowed q)
    (slot : i < q.store.size) :
    Defines (unchanged Unit) q (against q i) (Required env a q.path)
      ((expression a (some i) >>= fun _ => stored a) q) :=
  (callRules env allowed).store check start slot

theorem argument (check : InContext a (typing env a) (basis env allowed)) (ctx : Context env allowed q)
    (slot : i < q.store.size) (ordinary : Copyable q i) (mode : ParamMode) (other : Solve Var) :
    Defines (unchanged Unit) q (against q i) (Required env a q.path)
      (Calls.argument a i mode (expression a (some i)) other q) :=
  (callRules env allowed).argument check ctx slot ordinary mode other

theorem actual_defines (check : InContext a (typing env a) (basis env allowed)) (ctx : Context env allowed q)
    (slot : f.2.1 < q.store.size) (ordinary : Copyable q f.2.1) :
    Defines (ignored Calls.Roots) q (against q f.2.1) (Required env a q.path) (actual t roots a f q) :=
  (callRules env allowed).actual_defines check ctx slot ordinary

end ViveProofs.Inference.Bodies.Records
