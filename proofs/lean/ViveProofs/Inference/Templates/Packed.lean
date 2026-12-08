-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Templates
import Vive.Surface.Resolve.Names

/-! An intrinsic packed operation uses its authored spelling after
    resolution and a key distinct from a same-spelled declaration.
    Both scheme preflight and ordinary applications enforce the same
    arity and literal width. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Vive.Core.IR (LaneOp LaneWidth)

theorem intrinsic_spelling (t : Token) : Lanes.spelling (Lanes.intrinsic t) = t.text := by
  have front : ("$op." ++ t.text).front = '$' := rfl
  simp [Lanes.spelling, Lanes.intrinsic, Token.tagName, Token.constructorName, front]

theorem intrinsic_op (t : Token) : Lanes.parse? (Lanes.intrinsic t) = LaneOp.parse? t.text := by
  simp [Lanes.parse?, intrinsic_spelling]

theorem resolve_lane (t : Token) (alias : Bool) (u : Token) :
    Lanes.resolve? t alias = some u ↔ alias = false ∧ (∃ op, LaneOp.parse? t.text = some op) ∧
      u = Lanes.intrinsic t := by
  cases alias <;> cases key : LaneOp.parse? t.text <;> simp [Lanes.resolve?, key, eq_comm]

/-- Even a module called lane can declare add. The reserved operation
    avoids every canonical declaration key with lexical source names. -/
theorem intrinsic_separate (names : Resolve.Names) (t : Token)
    (a : '$' ∉ owner.toList) (b : '$' ∉ member.toList) (type : Bool) :
    (Lanes.intrinsic t).text ≠ names.canonical owner member type := by
  unfold Lanes.intrinsic Resolve.Names.canonical
  dsimp only
  split
  · intro eq
    have first := congrArg (fun s : String => s.toList[1]?) eq
    change some 'o' = some 'c' at first
    cases first
  have contains : '$' ∈ ("$op." ++ t.text).toList := by simp
  intro eq
  rw [eq] at contains
  by_cases q : (if type then names.qualifiedTypes else owner != names.root)
  · rw [if_pos q] at contains
    simp_all
  · rw [if_neg q] at contains
    exact b contains

theorem intrinsic_target (t : Token) (op : LaneOp) (env : TypeEnv) (declared : String → Bool) :
    Elaboration.Templates.lane? env declared t = some op ↔ Lanes.parse? t = some op ∧
      declared t.text = false ∧ env.signatures[t.text]? = none ∧ env.isRecord (env.asType t.text) = false := by
  cases e : Lanes.parse? t <;> simp [e, Elaboration.Templates.lane?, Option.bind_eq_some, guard, Std.HashMap.contains_eq_isSome_getElem?, and_assoc, and_comm]

def Packed (op : LaneOp) (args : Array Expr) :=
  args.size = (if op.unary then 2 else 3) ∧ ∃ site, ∃ w : LaneWidth, args.back? = some (.literal site w.bits)

private theorem width (n : Nat) : [8,16,32].contains n = true ↔ ∃ w : LaneWidth, n = w.bits := by
  simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.b8, rfl⟩
    · exact ⟨.b16, rfl⟩
    · exact ⟨.b32, rfl⟩
  · rintro ⟨w,rfl⟩
    cases w <;> simp [LaneWidth.bits]

theorem validate_iff (path : String) (token : Token) (op : LaneOp) (args : Array Expr) :
    Lanes.validate path token op args = .ok () ↔ Packed op args := by
  unfold Lanes.validate Packed
  by_cases h : args.size = (if op.unary then 2 else 3)
  · simp only [h, beq_self_eq_true, ↓reduceIte, pure_bind, true_and]
    cases args.back? with
    | none => simp [failAt]
    | some x =>
      cases x <;> simp [failAt, ←width]
      split <;> simp_all [pure, Except.pure]
  · simp [h, failAt, Bind.bind, Except.bind]

end ViveProofs.Inference.Templates
