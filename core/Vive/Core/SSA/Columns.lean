-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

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

/-- The common incoming definition, ignoring a parameter's own backedges. -/
def Value.commonIncoming? (self : Value) (values : List Value) : Option Value := do
  let first ← values.find? (· != self)
  guard <| values.all fun v => v == self || v == first
  return first

/-- Read each normalized input at most once, stopping when two nonself
    values differ. The parameter already stores its distinct inputs. -/
@[specialize] def Value.commonBy? (self : Value) (norm : Value → Value) : List Value → Option Value
  | [] => none
  | x :: xs =>
    let v := norm x
    if v == self then self.commonBy? norm xs
    else if xs.all (fun other => let w := norm other; w == self || w == v) then some v else none

namespace Parameter

abbrev Column := Nat × Value × List (Edge × Value)

def block (p : Parameter) := match p.value with | .param pc _ => pc | _ => 0

@[inline] def uniform? (p : Parameter) (norm : Value → Value) := p.value.commonBy? norm p.inputs

@[inline] def differences (p : Parameter) (norm : Value → Value) (base : Value) :
    Std.HashMap Value Nat × List (Edge × Value) := Id.run do
  let mut freq : Std.HashMap Value Nat := {}
  let mut edits := []
  for (e,raw) in p.overrides.toList do
    let v := norm raw
    if v != base then
      edits := (e,v) :: edits
      freq := freq.alter v fun k => some (k.getD 0 + 1)
  return (freq.insert base (p.arity-edits.length), edits)

def defaultKey (freq : Std.HashMap Value Nat) (base : Value) :=
  (freq.toList.foldl (fun best next =>
    if next.2 > best.2 || (next.2 == best.2 && compare next.1 best.1 == .lt) then next else best) (base,0)).1

/-- Canonicalize an incoming column without expanding its common value on
    every edge. A change of default traverses the edge list only when at
    least half of its entries already have explicit overrides. -/
@[specialize] def column (p : Parameter) (norm : Value → Value) : Column :=
  if p.arity ≤ 2 then
    (p.block,.vacant,p.edges.zip (p.inputs.map norm))
  else
    let base := norm p.common
    let (freq,patches) := differences p norm base
    let chosen := defaultKey freq base
    let edits := if chosen == base then patches else p.edges.filterMap fun e =>
      let v := norm (p.onEdge e)
      if v == chosen then none else some (e,v)
    (p.block,chosen,edits.mergeSort (fun a b => compare a.1 b.1 != .gt))

end Parameter
end Vive.Core.SSA
