-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body

/-! Objects referenced by scalar expressions and statements. The
    runtime choice of a conditional can require the types of both
    operands. The read set includes operands in unevaluated contexts. -/
namespace Vive.C.Scalar.Scoped

def references : Expr → List Object
  | .load p => [p]
  | .literal .. => []
  | .compileTime e | .index _ e | .cast _ e | .unary _ e | .unpredictable e | .builtinCount _ e | .wordCount _ e => references e
  | .binary _ a b | .andAlso a b | .orElse a b | .elementwise _ a b | .wordExtreme _ a b | .wordLanes _ _ a b => references a ++ references b
  | .cond t a b | .wordSelect t a b => references t ++ references a ++ references b

def involved : Action → List Object
  | .initializeConst _ e | .branch e _ => references e
  | .assign p e => p :: references e
  | .overflow _ x y p _ => p :: (references x ++ references y)

/-- Retain the objects visible in the enclosing scalar frame.
    Ordinary lvalues name the same positions in both frames. -/
structure View where
  inner : Address
  outer : Address
  visible : Nat → Bool

def clip (keep : Nat → Bool) (s : Store) : Store := fun i => if keep i then s i else none
def View.cut (v : View) := clip v.visible

abbrev View.Inside (v : View) (p : Place) := v.inner p = v.outer p ∧ v.visible (v.inner p)

def View.Allows (v : View) : Object → Prop
  | .temp _ => True
  | .outer p => v.Inside p

instance : Decidable (View.Allows v p) := by cases p <;> unfold View.Allows <;> infer_instance

abbrev View.Args (v : View) (args : List Actual) := ∀ x ∈ args, v.Inside x.place
abbrev View.Binds (v : View) (e : Expr) := ∀ x ∈ references e, v.Allows x

def View.Contains (v : View) : Block → Prop
  | .ret _ => True
  | .call s => v.Args s.args
  | .transfer f => ∀ a ∈ f.body, ∀ o ∈ involved a, v.Allows o

instance : Decidable (View.Contains v b) := by cases b <;> unfold View.Contains <;> infer_instance

end Vive.C.Scalar.Scoped
