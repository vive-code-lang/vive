-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Actual

/-! The procedure's arguments contribute their lexical
    obligations and hints in positional order. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Moves.inputs (h : Moves q z cs) (key : Inputs q fs) : Inputs z fs :=
  Inputs.after (q := erase q) (z := erase z) key h

def Parameters (target : Targets) (args : List Expr) (path : String) : Policy (World × List Ty) Unit :=
  fun g out => Arguments target path g.1 args g.2 out.2

private def First (target : Targets) (arg : Expr) (path : String) : Policy (World × List Ty) Unit :=
  fun g out => Value target path g.1 arg (g.2.headD boolTy) out.2

private def Rest (target : Targets) (args : List Expr) (path : String) : Policy ((World × List Ty) × Unit) Unit :=
  fun g out => Arguments target path g.1.1 args g.1.2.tail out.2

theorem list_arguments (args : List Expr) (fs : List Formal) (init : Calls.Roots)
    (same : args.length = fs.length) (start : Input heads q) (inputs : Inputs q fs)
    (recur : ∀ a ∈ args, Reads heads a) :
    Describes (ignored Calls.Roots) q (slots q fs) (Parameters heads.target args q.path) (scan t args fs init q) := by
  induction args generalizing fs init q with
  | nil =>
    cases fs <;> try contradiction
    have value := defines_value (decoder := ignored Calls.Roots) (ctx := slots q []) (x := init) (select := fun _ => ())
      (Change.quiet start.ready rfl rfl rfl) (fun _ h => h) trivial (fun _ => rfl)
    exact (lift value).congr (by simp [plain,Rule.value,Parameters,slots,nil])
  | cons a xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have rest : Inputs q fs := fun g h => inputs g (.tail _ h)
      obtain ⟨lt,permit⟩ := inputs f (.head _)
      have first : Describes (ignored Calls.Roots) q (slots q (f::fs)) (First heads.target a q.path) (actual t init a f q) :=
        (actual_correct (recur a (.head _)) start lt permit).congr fun _ _ _ => Iff.rfl
      have later (st z cs hs) (made : Issued (ignored Calls.Roots) q (slots q (f::fs)) (First heads.target a q.path) st z cs hs) :
          Describes (ignored Calls.Roots) z (extended (slots q (f::fs)) (ignored Calls.Roots) st)
            (Rest heads.target xs q.path) (scan t xs fs st z) := by
        have done := ih fs st (Nat.succ.inj same) (start.after made.move) (made.move.inputs rest)
          (fun b mem => recur b (.tail _ mem))
        rw [made.move.path] at done
        exact done.congr (by simp [Parameters,slots,extended,Rest,made.move.world])
      have emitted := Describes.bind (next := scan t xs fs) (inputs.captures start.base) first later
      exact emitted.congr (by simp [chain,Parameters,slots,First,Rest,cons])

theorem arguments (args : Array Expr) (fs : Array Formal)
    (size : args.size = fs.size) (start : Input heads q) (inputs : Inputs q fs.toList)
    (recur : ∀ a ∈ args, Reads heads a) :
    Describes (ignored Calls.Roots) q (slots q fs.toList) (Parameters heads.target args.toList q.path)
      (Traversal.foldPairsM (actual t) {} args fs q) := by
  rw [Traversal.foldPairsM_eq]
  exact list_arguments args.toList fs.toList {} size start inputs (by simpa using recur)

end ViveProofs.Inference.Bodies.Conversions
