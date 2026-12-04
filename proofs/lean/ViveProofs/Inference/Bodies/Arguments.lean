-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Actual
import ViveProofs.Inference.Traversal

/-! The compiler consumes corresponding arguments and parameters
    in source order. Every pair contributes the equation for its
    shared parameter cell and all recursively generated demands. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

def slots (q : Problem) (fs : List Formal) (σ : Assignment) :=
  (world q σ,fs.map fun f => σ f.2.1)

def Inputs (q : Problem) (fs : List Formal) :=
  ∀ f ∈ fs, f.2.1 < q.store.size ∧ Copyable q f.2.1

theorem Inputs.after (args : Inputs q fs) (step : Change q z cs) : Inputs z fs := by
  intro f mem
  obtain ⟨lt,val⟩ := args f mem
  exact ⟨Nat.lt_of_lt_of_le lt step.size,val.after step⟩

theorem Inputs.captures (args : Inputs q fs) (ctx : Context allowed q) : Captures q.store.size (slots q fs) :=
  fun σ τ eq => Prod.ext (ctx.captures σ τ eq) (List.map_congr_left fun f h => eq _ (args f h).1)

def Parameters (args : List Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => Args path g.1 args g.2 ds

def scan (t : Token) (es : List Expr) (fs : List Formal) (init : Calls.Roots) :=
  (es.zip fs).foldlM (fun st (arg,f) => actual t st arg f) init

namespace CallRules

variable (rules : CallRules allowed)

def Parameters (args : List Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => rules.actuals path g.1 args g.2 ds

private def First (arg : Expr) (path : String) : Rule (World × List Ty) Unit :=
  fun g _ ds => rules.term arg path g.1 (g.2.headD boolTy) ds

private def Rest (args : List Expr) (path : String) : Rule ((World × List Ty) × Unit) Unit :=
  fun g _ ds => rules.actuals path g.1.1 args g.1.2.tail ds

theorem list_arguments (args : List Expr) (fs : List Formal) (init : Calls.Roots)
    (same : args.length = fs.length) (start : rules.supports q) (inputs : Inputs q fs)
    (recur : ∀ a ∈ args, InContext a (rules.term a) rules.basis) :
    Defines (ignored Calls.Roots) q (slots q fs) (rules.Parameters args q.path) (scan t args fs init q) := by
  induction args generalizing fs init q with
  | nil =>
    cases fs <;> try contradiction
    have value := defines_value (decoder := ignored Calls.Roots) (ctx := slots q []) (x := init) (select := fun _ => ())
      (Change.quiet (rules.basic start).ready rfl rfl rfl) (fun _ h => h) trivial (fun _ => rfl)
    exact value.congr (by simp [Rule.value,Parameters,slots,rules.empty])
  | cons a xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have rest : Inputs q fs := fun g h => inputs g (.tail _ h)
      obtain ⟨lt,permit⟩ := inputs f (.head _)
      have first : Defines (ignored Calls.Roots) q (slots q (f::fs)) (First rules a q.path) (actual t init a f q) :=
        (rules.actual_defines (recur a (.head _)) start lt permit).congr fun _ _ _ => Iff.rfl
      have later (st z cs) (made : Generated (ignored Calls.Roots) q (slots q (f::fs)) (First rules a q.path) st z cs) :
          Defines (ignored Calls.Roots) z (extended (slots q (f::fs)) (ignored Calls.Roots) st)
            (Rest rules xs q.path) (scan t xs fs st z) := by
        have done := ih fs st (Nat.succ.inj same) (rules.after start made.state) (rest.after made.state)
          (fun b mem => recur b (.tail _ mem))
        rw [made.state.same.path] at done
        exact done.congr (by simp [Parameters,slots,extended,Rest,same_world made.state.same])
      have emitted := Defines.bind (next := scan t xs fs) (inputs.captures (rules.basic start)) first later
      exact emitted.congr (by simp [Rule.then,Parameters,slots,First,Rest,rules.cons])

theorem arguments (args : Array Expr) (fs : Array Formal)
    (size : args.size = fs.size) (start : rules.supports q) (inputs : Inputs q fs.toList)
    (recur : ∀ a ∈ args, InContext a (rules.term a) rules.basis) :
    Defines (ignored Calls.Roots) q (slots q fs.toList) (rules.Parameters args.toList q.path)
      (Traversal.foldPairsM (actual t) {} args fs q) := by
  rw [Traversal.foldPairsM_eq]
  exact rules.list_arguments args.toList fs.toList {} size start inputs (by simpa using recur)

end CallRules

theorem list_arguments (args : List Expr) (fs : List Formal) (init : Calls.Roots)
    (same : args.length = fs.length) (start : Context allowed q) (inputs : Inputs q fs)
    (recur : ∀ a ∈ args, InContext a (typing a) (basis allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs) (Parameters args q.path) (scan t args fs init q) :=
  (callRules allowed).list_arguments args fs init same start inputs recur

theorem arguments (args : Array Expr) (fs : Array Formal)
    (size : args.size = fs.size) (start : Context allowed q) (inputs : Inputs q fs.toList)
    (recur : ∀ a ∈ args, InContext a (typing a) (basis allowed)) :
    Defines (ignored Calls.Roots) q (slots q fs.toList) (Parameters args.toList q.path)
      (Traversal.foldPairsM (actual t) {} args fs q) :=
  (callRules allowed).arguments args fs size start inputs recur

end ViveProofs.Inference.Bodies
