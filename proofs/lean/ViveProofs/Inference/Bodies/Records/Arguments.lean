-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Actual

/-! The procedure reader imposes the positional
    contract on each actual in order. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

def Parameters (env : TypeEnv) (args : List Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => Args env path g.1 args g.2 ds

theorem list_arguments (args : List Expr) (fs : List Formal) (init : Calls.Roots)
    (same : args.length = fs.length) (start : Context env allowed q) (inputs : Inputs q fs)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs) (Parameters env args q.path) (scan t args fs init q) :=
  (callRules env allowed).list_arguments args fs init same start inputs recur

theorem arguments (args : Array Expr) (fs : Array Formal)
    (size : args.size = fs.size) (start : Context env allowed q) (inputs : Inputs q fs.toList)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs.toList) (Parameters env args.toList q.path)
      (Traversal.foldPairsM (actual t) {} args fs q) :=
  (callRules env allowed).arguments args fs size start inputs recur

end ViveProofs.Inference.Bodies.Records
