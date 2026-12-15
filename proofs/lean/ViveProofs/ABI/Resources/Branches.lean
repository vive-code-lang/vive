-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Values

/-! The discriminant selects exactly one physical union arm.
Global member ordinals begin after the preceding arms' fields. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources

variable {go : Handler}

private theorem accumulated (ts : Shapes) (i : Nat) (start : Option Nat) (rev : List (Plan → Plan)) :
    ts.collect i start rev = rev.foldl (fun p f => f p) (ts.collect i start []) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [Shapes.collect]
    split
    · exact accumulated ts _ _ rev
    · rw [accumulated ts _ _ (_ :: rev),accumulated ts _ _ [_]]
      rfl

private theorem collected (t : Shape) (ts : Shapes) (i : Nat) (start : Option Nat) :
    (Shapes.cons t ts).collect i start [] =
      t.plan.place i start (ts.collect (i+1) (start.map (· + t.width)) []) := by
  simp only [Shapes.collect]
  split
  · rename_i h
    cases start <;> simp [Plan.place,h,Plan.arm,Plan.field,Plan.followedBy]
  · rw [accumulated]
    rfl

theorem sequence (t : Shape) (ts : Shapes) (i : Nat) :
    (Shapes.cons t ts).plan i = (ts.plan (i+1)).followedBy (.field i t.plan) :=
  collected t ts i none

private theorem choose (t : Shape) (ts : Shapes) (tag start : Nat) :
    (Shapes.cons t ts).choose tag start = t.plan.arm tag start (ts.choose (tag+1) (start+t.width)) :=
  collected t ts tag (some start)

private theorem skipped (later : Shapes) (fields : Payloads) (start wanted tag base : Nat) (lt : wanted < tag) :
    (later.choose tag base).under go (.tagged wanted start fields) = some (.tagged wanted start fields,[]) := by
  cases later with
  | nil => rfl
  | cons t ts =>
    have ne : tag ≠ wanted := by omega
    have rest := skipped ts fields start wanted (tag+1) (base+t.width) (by omega)
    unfold Plan.under at rest
    simp only [choose,Plan.arm]
    split <;> simp [Plan.under,Plan.follow,ne,rest]
termination_by structural later

theorem branch (first last_ : List Shape) (term : Shape) (tag origin : Nat)
    (ran : term.plan.under go (.aggregate xs) = some (.aggregate ys,log)) :
    ((Shapes.ofList (first ++ term :: last_)).choose tag origin).under go
        (.tagged (tag+first.length) (origin+offset first) xs) =
      some (.tagged (tag+first.length) (origin+offset first) ys,log) := by
  induction first generalizing tag origin with
  | nil =>
    change ((Shapes.cons term (Shapes.ofList last_)).choose tag origin).under go
      (.tagged tag origin xs) = some (.tagged tag origin ys,log)
    rw [choose]
    unfold Plan.arm
    split
    · rename_i no
      rw [no] at ran
      cases Option.some.inj ran
      exact skipped _ _ _ _ _ _ (by omega)
    · unfold Plan.under at ran
      simp [Plan.under,Plan.follow,guard,ran]
  | cons t ts ih =>
    have ne : tag ≠ tag + (t :: ts).length := by simp
    have rest := ih (tag+1) (origin+t.width)
    have inc : tag + 1 + ts.length = tag + (t :: ts).length := by simp; omega
    have loc : origin + t.width + offset ts = origin + offset (t :: ts) := by simp [offset,Nat.add_assoc]
    rw [inc,loc] at rest
    unfold Plan.under Shapes.ofList at rest
    simp only [List.cons_append,Shapes.ofList,List.foldr_cons,choose,Plan.arm]
    split <;> simp only [Plan.under,Plan.follow,bne_iff_ne,if_pos ne,rest]
    rfl

end ViveProofs.ABI.Resources
