-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Scope
import ViveProofs.Inference.Templates.Lexical.Head

/-! A public numeric declaration must have bound lexical reads
    and applicable call heads. Every argument and both operands
    are checked. Each match arm extends its own lexical scope. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Locals Definitions)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)
open Elaboration.Templates (scopedExpression scopedArm)

mutual
  inductive VisibleTerm (env : TypeEnv) (defs : Definitions) (b : String) : Vars → Expr → Prop where
    | literal : VisibleTerm env defs b xs (.literal s v)
    | boolean : VisibleTerm env defs b xs (.boolean s v)
    | bound (visible : (env.endpoint? xs.contains (some (.named b)) owner field).isSome) :
        VisibleTerm env defs b xs (.field owner field)
    | name (found : token.text ∈ xs) : VisibleTerm env defs b xs (.name token)
    | unary (operand : VisibleTerm env defs b xs arg) : VisibleTerm env defs b xs (.unary op arg)
    | binary (l : VisibleTerm env defs b xs left) (r : VisibleTerm env defs b xs right) :
        VisibleTerm env defs b xs (.binary op left right)
    | call (head : Applicable env defs b t args) (values : ∀ arg ∈ args, VisibleTerm env defs b xs arg) :
        VisibleTerm env defs b xs (.call t args)
    | matchValue (scrut : VisibleTerm env defs b xs arg) (arms : ∀ row ∈ rows, VisibleArm env defs b xs row) :
        VisibleTerm env defs b xs (.matchValue t arg rows)

  inductive VisibleArm (env : TypeEnv) (defs : Definitions) (b : String) : Vars → Arm → Prop where
    | mk (pattern : Pattern xs names inner) (body : VisibleTerm env defs b inner arg) :
        VisibleArm env defs b xs (tag,names,arrow,arg)
end

private theorem terms_and_arms (env : TypeEnv) (defs : Definitions) (path b : String) :
    (∀ xs arg, scopedExpression env defs path b xs arg = .ok () ↔ VisibleTerm env defs b xs arg) ∧
    (∀ xs row, scopedArm env defs path b xs row = .ok () ↔ VisibleArm env defs b xs row) := by
  apply Elaboration.Templates.scopedExpression.mutual_induct
    (fun xs arg => scopedExpression env defs path b xs arg = .ok () ↔ VisibleTerm env defs b xs arg)
    (fun xs row => scopedArm env defs path b xs row = .ok () ↔ VisibleArm env defs b xs row)
  case case1 => intros; rw [scopedExpression]; exact ⟨fun _ => .literal, fun _ => rfl⟩
  case case2 => intros; rw [scopedExpression]; exact ⟨fun _ => .boolean, fun _ => rfl⟩
  case case3 =>
    intro locals tok hit
    rw [scopedExpression, if_pos hit]
    exact ⟨fun _ => .name (Std.HashSet.mem_iff_contains.mpr hit), fun _ => rfl⟩
  case case4 =>
    intro locals tok no
    rw [scopedExpression, if_neg no]
    constructor
    · intro h; cases h
    · intro h
      cases h with
      | name mem => exact (no (Std.HashSet.mem_iff_contains.mp mem)).elim
  case case5 =>
    intro _ _ _ arg
    rw [scopedExpression, arg]
    exact ⟨.unary, fun h => by cases h; assumption⟩
  case case6 =>
    intro _ _ _ _ left right
    rw [scopedExpression,unit_bind,left,right]
    exact ⟨fun h => .binary h.1 h.2, fun v => by cases v; constructor <;> assumption⟩
  case case7 =>
    intro xs t args children
    rw [scopedExpression,unit_bind,head_iff]
    change _ ∧ visit args (scopedExpression env defs path b xs) = .ok () ↔ _
    rw [visit_rule children]
    exact ⟨fun h => .call h.1 h.2, fun v => by cases v; constructor <;> assumption⟩
  case case8 =>
    intro xs t x arms scrut rows
    rw [scopedExpression,unit_bind,scrut]
    change _ ∧ visit arms (scopedArm env defs path b xs) = .ok () ↔ _
    rw [visit_rule rows]
    exact ⟨fun h => .matchValue h.1 h.2, fun v => by cases v; constructor <;> assumption⟩
  case case9 =>
    intro xs owner field
    rw [scopedExpression,bound_read]
    exact ⟨fun h => .bound h.1, fun h => by cases h; exact ⟨by assumption,rfl⟩⟩
  case case10 =>
    intros
    constructor
    · intro h
      rw [Elaboration.Templates.scopedExpression.eq_9] at h <;> first | assumption | cases h
    · intro h; cases h <;> simp_all
  case case11 =>
    intro _ _ _ _ _ arg
    rw [scopedArm,bind_ok]
    simp only [pattern_iff,arg]
    exact ⟨fun ⟨_, x, y⟩ => .mk x y, fun w => by cases w; apply Exists.intro; constructor <;> assumption⟩

theorem visible_iff (env : TypeEnv) (defs : Definitions) (path b : String) (xs : Vars) (arg : Expr) :
    scopedExpression env defs path b xs arg = .ok () ↔ VisibleTerm env defs b xs arg :=
  (terms_and_arms env defs path b).1 xs arg

end ViveProofs.Inference.Templates.Lexical
