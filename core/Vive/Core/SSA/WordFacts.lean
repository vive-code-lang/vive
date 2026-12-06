-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Query

namespace Vive.Core.SSA.WordFacts

def wordFacts (c : Context) : SSA.Word → StateM Cache Known
  | .literal n => pure (literal n) | .use v => known c v | .load _ => pure {}

/-- The checked word forms are ordinary comparisons. Keep their algebra
    here so static analysis and guarded versions ask the same question. -/
structure Fits where
  op : Bin
  left : Word
  right : Word
  result : Value

def sameValue (x y : Word) := x.value?.isSome && x.value? == y.value?

def Fits.admits (f : Fits) (x y : Known) : Bool :=
  match f.op with
  | .mul => x.high.toNat * y.high.toNat < UInt64.size
  | .add => x.high ≤ all - y.high
  | _ => false

def noWrap? (p : CheckedProc) (cmp : Cmp) (a b : Word) : Option Fits := do
  let (dst, product) ← match cmp,a,b with
    | .eq,.use dst,.literal 0 | .eq,.literal 0,.use dst => some (dst,true)
    | .le,_,.use dst => some (dst,false)
    | _,_,_ => none
  let .result pc _ true := dst | none
  match p.graph.sites[pc]!.instruction with
  | .step (.bin .mulHi _ x y) .. =>
    guard product
    return ⟨.mul,x,y,dst⟩
  | .step (.bin .add _ x y) .. =>
    guard (!product && (sameValue a x || sameValue a y))
    return ⟨.add,x,y,dst⟩
  | _ => none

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

private def incomingGuards (p : CheckedProc) : Array (Option Edge) := Id.run do
  let mut seen := Array.replicate p.code.size false
  let mut edges := Array.replicate p.code.size none
  if !seen.isEmpty then seen := seen.set! 0 true
  for h : pc in [:p.code.size] do
    for (dst,exit) in SSA.successors p.code[pc] do
      if p.graph.heads[dst]! != dst then continue
      if seen[dst]! then edges := edges.set! dst none
      else
        seen := seen.set! dst true
        if p.code[pc] matches .step (.cmp ..) .. then edges := edges.set! dst (some (.from pc exit))
  return edges

def contextOf (p : CheckedProc) (formals : Array (Option UInt64)) : Context :=
  ⟨p,formals,Std.HashMap.ofList (p.graph.parameters.toList.map fun a => (a.value,a)),Thunk.mk (fun _ => incomingGuards p)⟩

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
