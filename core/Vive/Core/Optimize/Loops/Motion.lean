-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered.Body
import Vive.Core.Optimize.Loops.Facts

namespace Vive.Core.Loops.Motion

private def Plan.add (plan : Plan) (item : Item) : Plan :=
  ⟨plan.items.push item,plan.positions.insert item.pc plan.items.size⟩

private structure Context (p : CheckedProc) where
  region : Region
  facts : Facts p
  occupied : Nat → Bool

private def Context.entry? (c : Context p) (v : SSA.Value) : Option Arg := do
  let arg ← headerArg? p c.region v
  if let .reg i := arg then
    guard (c.occupied i)
  return arg

private def Context.invariant? (c : Context p) (v : SSA.Value) : Option Operand := do
  let available : Bool := match v with
    | .literal _ | .input _ => true
    | .result pc .. | .param pc _ =>
      !c.region.contains pc || c.facts.recurrences.any (fun r => r.value == v && r.step == 0)
    | _ => false
  guard available
  let arg ← c.entry? v
  return .entry arg

private structure Builder where
  values : Std.HashMap SSA.Value (Option Operand) := {}
  plan : Plan := {}
  deriving Inhabited

/-- Follow total word operations by SSA definition. A dependency declared
    later in source order is still initialized before its first scratch use. -/
private partial def materialize (c : Context p) (v : SSA.Value) : StateM Builder (Option Operand) := do
  if let some input := c.invariant? v then return some input
  if let some saved := (← get).values[v]? then return saved
  modify fun b => {b with values := b.values.insert v none}
  let .result pc dst true := v | return none
  unless c.region.contains pc do return none
  let .step op .. := p.graph.sites[pc]!.instruction | return none
  let read := fun (w : SSA.Word) => match w with
    | .literal n => pure (some (Operand.entry (.lit n)))
    | .use name => materialize c name
    | .load _ => pure none
  let expression : Option Init ← match op with
    | .bin f _ a b => do
      let some x ← read a | pure none
      let some y ← read b | pure none
      pure (some (Init.binary f x y))
    | .countZeros side _ a => do pure ((← read a).map (Init.zeros side))
    | .select cmp _ a b yes no => do
      let some x ← read a | pure none
      let some y ← read b | pure none
      let some t ← read yes | pure none
      let some f ← read no | pure none
      pure (some (Init.select cmp x y t f))
    | _ => pure none
  let some init := expression | return none
  let b ← get
  let temporary := Operand.temp b.plan.items.size
  set ({values := b.values.insert v (some temporary),plan := b.plan.add ⟨pc,dst,init,0⟩} : Builder)
  return some temporary

private def result? (site : SSA.Site) : Option SSA.Value := do
  let .step op .. := site.instruction | none
  let dst ← match op with
    | .bin _ d .. | .select _ d .. | .countZeros _ d .. => some d
    | _ => none
  let .value _ _ (some v@(.result ..)) _ := dst | none
  return v

/-- Hoist pure invariant word DAGs and replace scaled induction expressions
    by one initialization and a modular addition per completed lap. -/
def select (defs : Definitions p) (r : Region) (facts : Facts p) : Plan := Id.run do
  let c : Context p := ⟨r,facts,p.occupiedAt r.header⟩
  let run : StateM Builder (Array SSA.Value) := do
    let mut scaled := #[]
    for pc in r.members do
      let site := p.graph.sites[pc]!
      if let some v := result? site then
        if (← materialize c v).isNone &&
            (site.instruction matches .step (.bin .mul ..) .. | .step (.bin .shl ..) ..) then
          scaled := scaled.push v
    return scaled
  let (scaled,b) := run.run {}
  if scaled.isEmpty then return b.plan
  let forms := defs.scalarForms r facts scaled
  let mut plan := b.plan
  for v in scaled do
    let .result pc dst true := v | continue
    let some f := forms[v]? | continue
    let some atom := f.atom | continue
    let some induction := facts.recurrences.find? (·.value == atom) | continue
    let some base := c.entry? atom | continue
    let delta := f.scale * ((induction.step % (UInt64.size : Int)).toNat).toUInt64
    plan := plan.add ⟨pc,dst,.linear base f.scale f.offset,delta⟩
  return plan

end Vive.Core.Loops.Motion
