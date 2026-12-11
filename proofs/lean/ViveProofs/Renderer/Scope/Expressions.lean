-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Scope.References

/-! Expression evaluation depends only on the syntactic read set.
    This includes possible undefined operations and type discovery
    in unchosen operands. Compiler hints are shared. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {get other : Lookup}

def Agree (get other : Lookup) (input : List Object) := ∀ x ∈ input,get x = other x

@[simp] private theorem together : Agree get other (xs ++ ys) ↔ Agree get other xs ∧ Agree get other ys := by
  exact List.forall_mem_append

@[simp] private theorem single : Agree get other [x] ↔ get x = other x := by simp [Agree]

theorem reads_type (e : Expr) (h : Agree get other (references e)) : e.type get = e.type other := by
  induction e <;> simp_all [references,Expr.type]
  case unary op x ih => cases op <;> simp_all [Expr.type]

theorem reads_value (e : Expr) (h : Agree get other (references e)) : e.eval get ops = e.eval other ops := by
  induction e <;> simp_all [references,Expr.eval]
  case cond => rw [reads_type _ h.2.1,reads_type _ h.2.2]

end ViveProofs.Renderer.Scoped
