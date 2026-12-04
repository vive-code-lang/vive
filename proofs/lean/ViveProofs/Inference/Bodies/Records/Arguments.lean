-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Actual

/-! The procedure reader imposes the positional
    contract on each actual in order. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

def Parameters (env : TypeEnv) (args : List Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => Args env path g.1 args g.2 ds

private def First (env : TypeEnv) (arg : Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => Typed env path g.1 arg (g.2.headD boolTy) ds

private def Rest (env : TypeEnv) (args : List Expr) (path : String) : Rule ((World × List Ty) × Unit) Unit :=
  fun g _ ds => Args env path g.1.1 args g.1.2.tail ds

theorem list_arguments (args : List Expr) (fs : List Formal) (init : Calls.Roots)
    (same : args.length = fs.length) (start : Context env allowed q) (inputs : Inputs q fs)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs) (Parameters env args q.path) (scan t args fs init q) := by
  induction args generalizing fs init q with
  | nil =>
    cases fs <;> try contradiction
    have value := defines_value (decoder := ignored Calls.Roots) (ctx := slots q []) (x := init) (select := fun _ => ())
      (Change.quiet start.ready rfl rfl rfl) (fun _ h => h) trivial (fun _ => rfl)
    exact value.congr (by simp [Rule.value,Parameters,slots,nil])
  | cons a xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have rest : Inputs q fs := fun g h => inputs g (.tail _ h)
      obtain ⟨lt,permit⟩ := inputs f (.head _)
      have first : Defines (ignored Calls.Roots) q (slots q (f::fs)) (First env a q.path) (actual t init a f q) :=
        (actual_defines (recur a (.head _)) start lt permit).congr fun _ _ _ => Iff.rfl
      have later (st z cs) (made : Generated (ignored Calls.Roots) q (slots q (f::fs)) (First env a q.path) st z cs) :
          Defines (ignored Calls.Roots) z (extended (slots q (f::fs)) (ignored Calls.Roots) st)
            (Rest env xs q.path) (scan t xs fs st z) := by
        have done := ih fs st (Nat.succ.inj same) (start.after made.state) (rest.after made.state)
          (fun b mem => recur b (.tail _ mem))
        rw [made.state.same.path] at done
        exact done.congr (by simp [Parameters,slots,extended,Rest,same_world made.state.same])
      have emitted := Defines.bind (next := scan t xs fs) (inputs.captures start.basic) first later
      exact emitted.congr (by simp [Rule.then,Parameters,slots,First,Rest,cons])

theorem arguments (args : Array Expr) (fs : Array Formal)
    (size : args.size = fs.size) (start : Context env allowed q) (inputs : Inputs q fs.toList)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs.toList) (Parameters env args.toList q.path)
      (Traversal.foldPairsM (actual t) {} args fs q) := by
  rw [Traversal.foldPairsM_eq]
  exact list_arguments args.toList fs.toList {} size start inputs (by simpa using recur)

end ViveProofs.Inference.Bodies.Records
