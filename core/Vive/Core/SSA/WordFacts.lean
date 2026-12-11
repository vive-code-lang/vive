-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Query

namespace Vive.Core.SSA.WordFacts

def wordFacts (c : Context) : SSA.Word → StateM Cache Known
  | .literal n => pure (literal n) | .use v => known c v | .load _ => pure {}

@[inline] def factsAt (c : Context) (pc : Nat) (w : Word) : StateM Cache Known := do
  let bounds ← wordFacts c w
  return match w with | .use v => atSite c pc v bounds | _ => bounds

def comparisonAt (c : Context) (pc : Nat) (cmp : Cmp) (a b : SSA.Word) : StateM Cache (Option Bool) := do
  if let some answer := compare? cmp (← factsAt c pc a) (← factsAt c pc b) then return some answer
  if let some fit := noWrap? c.p cmp a b then
    if fit.op matches .add then
      let x ← wordFacts c fit.left
      let y ← wordFacts c fit.right
      if fit.admits x y then return some true
  return none

/-- Facts for the value in a physical formal at this checked program point. -/
def slotAt (c : Context) (pc slot : Nat) : StateM Cache Known := do
  let some v := c.p.graph.valueAt? pc slot | return {}
  factsAt c pc (.use v)

/-- The other operand may be a bounded expression, such as a quotient.
    The comparison applies only inside its single-entry successor. -/
private def upperOperand? (c : Context) (pc : Nat) (v : Value) : Option Word := do
  let .from i exit ← siteEdge? c pc v | none
  let .step (.cmp cmp left right) .. := c.p.graph.sites[i]!.instruction | none
  let relation := cmp.edge (exit == .success)
  if relation.impliesLE && left.value? == some v then return right
  if relation.flip.impliesLE && right.value? == some v then return left
  none

private def productOperand (c : Context) (pc : Nat) (w : Word) : StateM Cache Known := do
  let bounds ← wordFacts c w
  let .use v := w | return bounds
  let some upper := upperOperand? c pc v | return bounds
  return bounds.refine .atMost (← wordFacts c upper).high

/-- Cache definitions separately from the edge facts applied at each use. -/
def highProducts (c : Context) : StateM Cache (Std.HashMap Nat UInt64) := do
  let mut found := {}
  for h : pc in [:c.p.graph.sites.size] do
    let .step (.bin .mulHi _ x y) .. := c.p.graph.sites[pc].instruction | continue
    let result := binKnown .mulHi (← productOperand c pc x) (← productOperand c pc y)
    if result.low == result.high then found := found.insert pc result.low
  return found

/-- Only provable comparisons occupy the result. All queries in a worker
    use the same procedure-local definition cache. -/
def decisions (c : Context) : StateM Cache (Std.HashMap Nat Bool) := do
  let mut found := {}
  for h : pc in [:c.p.graph.sites.size] do
    let .step (.cmp cmp a b) .. := c.p.graph.sites[pc].instruction | continue
    if let some take ← comparisonAt c pc cmp a b then
      found := found.insert pc take
  return found

end Vive.Core.SSA.WordFacts
