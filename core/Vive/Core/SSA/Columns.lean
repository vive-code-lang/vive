-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names

namespace Vive.Core.SSA

instance : LawfulBEq Exit where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

instance : LawfulBEq Edge where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all! [BEq.beq,instBEqEdge]
    exact eq_of_beq h.2
  rfl := by
    intro a
    cases a <;> simp! [BEq.beq,instBEqEdge]
    exact beq_self_eq_true _

/-- Find a common input across raw edges or normalized values. Ignore
    the parameter's own backedges and stop at the first disagreement. -/
@[specialize] def Value.commonBy? (self : Value) (norm : α → Value) : List α → Option Value
  | [] => none
  | x :: xs =>
    let v := norm x
    if v == self then self.commonBy? norm xs
    else if xs.all (fun other => let w := norm other; w == self || w == v) then some v else none

namespace Parameter

def block (p : Parameter) := match p.value with | .param pc _ => pc | _ => 0

@[inline] def uniform? (p : Parameter) (norm : Value → Value) := p.value.commonBy? norm p.inputs

@[inline] def agreesOnOverrides (p q : Parameter) (norm : Value → Value) :=
  p.overrides.fold (init:=true) fun passed e v =>
    passed && norm v == norm (q.overrides.getD e q.common)

/-- When the defaults agree, only the exceptions on either side need checking. -/
@[inline] def agrees (p q : Parameter) (norm : Value → Value) :=
  p.block == q.block &&
    if p.arity > 2 && q.arity > 2 && (p.common == q.common || norm p.common == norm q.common) then
      p.agreesOnOverrides q norm && q.agreesOnOverrides p norm
    else p.edges.all fun e => norm (p.onEdge e) == norm (q.onEdge e)

end Parameter
end Vive.Core.SSA
