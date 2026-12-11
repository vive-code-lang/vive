-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Numeric

/-! Both logical operands are Boolean. Equality compares
    two values of a common scalar type and returns Bool. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

def logical (n : String) := n == "&&" || n == "||"
def equality (n : String) := n == "==" || n == "!="
def Operator (n : String) := logical n = true ∨ equality n = true

def logicRule : Two := fun _ (x,y) t ds => x = boolTy ∧ y = boolTy ∧ t = boolTy ∧ ds = []

def equalRule (op : Token) : Two := fun path (x,y) t ds =>
  x = y ∧ t = boolTy ∧ ds = [⟨path,op.toSite,.scalar,x⟩]

def rule (op : Token) := if logical op.text then logicRule else equalRule op

theorem only (h : Operator n) : ¬NumericOperator n := by
  simp [Operator,logical,equality] at h
  rcases h with (h|h)|(h|h) <;> subst n <;> simp [NumericOperator]

theorem equal_plain (h : equality op) : logical op = false ∧ IntegerOp.shift? op = none := by
  simp [equality] at h
  rcases h with rfl|rfl <;> simp [logical, IntegerOp.shift?]

end ViveProofs.Inference.Predicates
