-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered.Body
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Query

namespace Vive.Core.Loops.Motion

private def Plan.add (plan : Plan) (item : Item) : Plan :=
  let ⟨items,positions⟩ := plan
  let positions := positions.insert item.pc items.size
  ⟨items.push item,positions⟩

private structure Context (p : CheckedProc) where
  region : Region
  facts : Facts p
  occupied : Nat → Bool

private def Context.entry? (c : Context p) (v : SSA.Value) : Option Arg := do
  let arg ← headerArg? p c.region v
  if let .reg i := arg then
    guard (c.occupied i)
  return arg

private structure Builder where
  values : Array (Option (Option Operand))
  plan : Plan := {}
  deriving Inhabited

private abbrev Build (α : Type) := OptionT (@Query.Ask Builder Operand) α

/-- Follow definitions in dependency order. A failed operand preserves
    earlier initializers and the pending entry that breaks cycles. -/
private def materialize (c : Context p) : Query.Lookup Builder Operand := fun v s => Id.run do
  -- Only a header parameter can have a zero-step recurrence.
  if invariant c.region v || ((v matches .param ..) &&
      c.facts.recurrences.any fun r => r.step == 0 && r.value == v) then
    if v matches .boolean _ then return .answer none s
    return .answer ((c.entry? v).map Operand.entry) s
  let .result pc dst true := v | return .answer none s
  -- The traversal visits the whole region. Each initializer has one result.
  let i := c.region.index pc
  if let some result := s.values[i]! then return .answer result s
  let s := {s with values := s.values.set! i (some none)}
  let .step op .. := p.graph.sites[pc]!.instruction | return .answer none s
  return (initializer op).run (fun item builder =>
    match item with
    | none => .answer none builder
    | some init =>
      let temp := some (Operand.temp builder.plan.items.size)
      .answer temp ⟨builder.values.set! i (some temp),builder.plan.add ⟨pc,dst,init,0⟩⟩) s
where
  read (w : SSA.Word) : Build Operand := OptionT.mk (Query.word (fun n => Operand.entry (.lit n)) w)
  initializer : Operation SSA.Binding SSA.Word → Build Init
    | .bin f _ a b => return .binary f (← read a) (← read b)
    | .countZeros side _ a => return .zeros side (← read a)
    | .select cmp _ a b yes no => return .select cmp (← read a) (← read b) (← read yes) (← read no)
    | _ => failure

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
        if (← Query.value (materialize c) v).isNone &&
            (site.instruction matches .step (.bin .mul ..) .. | .step (.bin .shl ..) ..) then
          scaled := scaled.push v
    return scaled
  let (scaled,b) := run.run {values := Array.replicate r.size none}
  if scaled.isEmpty then return b.plan
  return defs.foldForms r facts scaled b.plan fun plan v f => Id.run do
    let .result pc dst true := v | return plan
    let some atom := f.atom | return plan
    let some induction := facts.recurrences.find? (·.value == atom) | return plan
    let some base := c.entry? atom | return plan
    let delta := f.scale * ((induction.step % (UInt64.size : Int)).toNat).toUInt64
    return plan.add ⟨pc,dst,.linear base f.scale f.offset,delta⟩

end Vive.Core.Loops.Motion
