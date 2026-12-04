-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Values

/-! The discriminant selects exactly one physical union arm.
Global member ordinals begin after the preceding arms' fields. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources

private theorem skipped (later : Shapes) (fields : Payloads) (start wanted tag base : Nat) (lt : wanted < tag) :
    (later.choose tag base).run (.tagged wanted start fields) = some (.tagged wanted start fields,[]) := by
  cases later with
  | nil => rfl
  | cons t ts =>
    have ne : tag ≠ wanted := by omega
    have rest := skipped ts fields start wanted (tag+1) (base+t.width) (by omega)
    unfold Plan.run at rest
    simp only [Shapes.choose,Plan.arm]
    split <;> simp [Plan.run,Plan.runBy,ne,rest]
termination_by structural later

theorem branch (first last_ : List Shape) (term : Shape) (tag origin : Nat)
    (ran : term.plan.run (.aggregate xs) = some (.aggregate ys,log)) :
    ((Shapes.ofList (first ++ term :: last_)).choose tag origin).run
        (.tagged (tag+first.length) (origin+offset first) xs) =
      some (.tagged (tag+first.length) (origin+offset first) ys,log) := by
  induction first generalizing tag origin with
  | nil =>
    change (term.plan.arm tag origin ((Shapes.ofList last_).choose (tag+1) (origin+term.width))).run
      (.tagged tag origin xs) = some (.tagged tag origin ys,log)
    unfold Plan.arm
    split
    · rename_i no
      rw [no] at ran
      cases Option.some.inj ran
      exact skipped _ _ _ _ _ _ (by omega)
    · unfold Plan.run at ran
      simp [Plan.run,Plan.runBy,guard,ran]
  | cons t ts ih =>
    have ne : tag ≠ tag + (t :: ts).length := by simp
    have rest := ih (tag+1) (origin+t.width)
    have inc : tag + 1 + ts.length = tag + (t :: ts).length := by simp; omega
    have loc : origin + t.width + offset ts = origin + offset (t :: ts) := by simp [offset,Nat.add_assoc]
    rw [inc,loc] at rest
    unfold Plan.run at rest
    simp only [List.cons_append,Shapes.ofList,Shapes.choose,Plan.arm]
    split <;> simp only [Plan.run,Plan.runBy,bne_iff_ne,if_pos ne,rest]
    rfl

end ViveProofs.ABI.Resources
