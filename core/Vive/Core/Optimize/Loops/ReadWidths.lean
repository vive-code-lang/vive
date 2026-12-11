-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.BitDemand.Plan

namespace Vive.Core.Loops

abbrev StepCache := Std.HashMap (Nat × SSA.Value) (Option Linear)

/-- Project only the rate relative to the counted column. Every nonliteral
    origin stays symbolic, even at rate zero, so a varying column times an
    unknown pitch cannot masquerade as a known stride. -/
private partial def column? (p : CheckedProc) (r : Region) (counter v : SSA.Value) :
    StateM StepCache (Option Linear) := do
  let moving := fun n => ({atom := some counter,scale := n,offset := 0} : Linear)
  if let .literal n := v then return some ⟨none,0,n⟩
  if invariant r v then return some (moving 0)
  if v == counter then return some (moving 1)
  let .result pc home true := v | return none
  let key := (r.header,v)
  let prior ← modifyGet fun (cache : StepCache) => cache.getThenInsertIfNew? key none
  if let some previous := prior then return previous
  let .step (.bin op dst left right) .. := p.graph.sites[pc]!.instruction | return none
  unless dst.home == home do return none
  let some a := left.value? | return none
  let some b := right.value? | return none
  let some x ← column? p r counter a | return none
  let some y ← column? p r counter b | return none
  let rate :=
    if x.atom.isNone && y.atom.isNone then x.binary op y
    else if x.scale == 0 && y.scale == 0 then some (moving 0)
    else (x.binary op y).map (fun z => moving z.scale)
  if rate.isSome then modify (·.insert key rate)
  return rate

/-- An independent row origin may prevent a one-base span. For load width
    decisions the change per lap still suffices. -/
def Facts.readStep? {p : CheckedProc} (f : Facts p) (r : Region) (pc : Nat) :
    StateM StepCache (Option Int) := do
  if let some span := spanAt? f.accesses pc then return some span.step
  let some trip := f.trip | return none
  let .step op .. := p.graph.sites[pc]!.instruction | return none
  let index := match op with
    | .byteLoad _ _ i _ | .octetLoad _ _ i _ => i.value?
    | _ => none
  let some index := index | return none
  let rate ← column? p r (.param r.header trip.counter) index
  return rate.map fun x => Linear.signed x.scale * trip.step

private structure PackedReads where
  steps : StepCache := {}
  inputs : Std.HashMap (Nat × Nat) (Option (Nat × Int)) := {}
  paired : Std.HashSet Nat := {}

/-- Follow the integer payload of a store within one lap. Each subexpression
    needs one representative to recognize a pair when its operands meet. -/
private partial def PackedReads.input? {p : CheckedProc} (loop : Analysis p)
    (bits : BitDemand.Plan) (k : Nat) (layout : ByteLayout) (v : SSA.Word) :
    StateM PackedReads (Option (Nat × Int)) := do
  let .use (.result pc _ true) := v | return none
  unless loop.info.directOwners[pc]? == some k do return none
  let key := (pc,layout.bytes)
  if let some previous := (← get).inputs[key]? then return previous
  modify fun s => {s with inputs := s.inputs.insert key none}
  let follow := PackedReads.input? loop bits k layout
  let input ← match p.graph.sites[pc]!.instruction with
    | .step (.set _ x) .. => follow x
    | .step (.bin _ _ x y) .. | .step (.scalar _ (.integer _ x y)) .. => do
      let left ← follow x
      let right ← follow y
      if let some (a,sa) := left then
        if let some (b,sb) := right then
          if a != b && sa == sb then modify fun s => {s with paired := (s.paired.insert a).insert b}
      pure (left <|> right)
    | _ => do
      unless bits.windows[pc]?.any (·.logical == layout) do return none
      let step ← modifyGet fun s =>
        let (step,steps) := (loop.facts[k]!.readStep? loop.info.regions[k]! pc).run s.steps
        (step,{s with steps})
      return (step.filter (·.natAbs == layout.bytes)).map (pc,·)
  modify fun s => {s with inputs := s.inputs.insert key input}
  return input

/-- Preserve contiguous lanes feeding a same-width store. Matching strides
    can only restore the logical read, never remove a bounds check. -/
def pairedReads {p : CheckedProc} (loop : Analysis p) (bits : BitDemand.Plan) : Std.HashSet Nat := Id.run do
  if loop.facts.isEmpty || bits.windows.size < 2 then return {}
  let mut reads : PackedReads := {}
  for (_,pc) in loop.definitions.accessSites do
    let .step (.byteStore _ _ value layout) .. := p.graph.sites[pc]!.instruction | continue
    unless layout matches .u16le | .u32le | .u64le do continue
    let k := loop.info.directOwners[pc]!
    unless k < loop.facts.size do continue
    reads := ((PackedReads.input? loop bits k layout value).run reads).2
  return reads.paired

end Vive.Core.Loops
