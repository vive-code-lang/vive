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

/-- Canonical incoming definitions used as the merge key for a parameter. -/
structure Column where
  block : Nat
  common : Value
  overrides : List (Edge × Value)
  deriving BEq, Hashable

instance : LawfulBEq Column where
  eq_of_beq := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
    change (a == x && (b == y && c == z)) = true at h
    simpa using h
  rfl := by
    rintro ⟨a,b,c⟩
    change (a == a && (b == b && c == c)) = true
    simp

def block (p : Parameter) := match p.value with | .param pc _ => pc | _ => 0

@[inline] def uniform? (p : Parameter) (norm : Value → Value) := p.value.commonBy? norm p.inputs

/-- Project either the stored overrides or a complete edge list onto
    the exceptions to a chosen default. -/
@[inline] def exceptions (base : Value) (rows : List α) (edge : α → Edge) (value : α → Value) :=
  rows.filterMap fun row =>
    let v := value row
    if v == base then none else some (edge row,v)

/-- A strict majority needs no histogram. Break other frequency ties
    by value order to give equal incoming columns the same key. -/
def defaultKey (arity : Nat) (base : Value) (edits : List (Edge × Value)) : Value :=
  let count := edits.length
  let common := arity - count
  if common > count then base else
    let freq : Std.HashMap Value Nat := edits.foldl (fun table row =>
      table.alter row.2 fun k => some (k.getD 0 + 1)) {}
    (freq.fold (init:=(base,common)) fun best key n =>
      if n > best.2 || (n == best.2 && compare key best.1 == .lt) then (key,n) else best).1

/-- Canonicalize an incoming column without expanding its common value on
    every edge. A change of default traverses the edge list only when at
    least half of its entries already have explicit overrides. -/
@[specialize] def column (p : Parameter) (norm : Value → Value) : Column :=
  if p.arity ≤ 2 then
    ⟨p.block,.vacant,p.edges.zip (p.inputs.map norm)⟩
  else
    let base := norm p.common
    let patches := exceptions base p.overrides.toList Prod.fst (norm ∘ Prod.snd)
    let chosen := defaultKey p.arity base patches
    let edits := if chosen == base then patches else exceptions chosen p.edges id (norm ∘ p.onEdge)
    ⟨p.block,chosen,edits.mergeSort (fun a b => compare a.1 b.1 != .gt)⟩

end Parameter
end Vive.Core.SSA
