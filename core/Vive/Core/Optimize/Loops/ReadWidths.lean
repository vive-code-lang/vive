-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.Loops.Query
import Vive.Core.Optimize.BitDemand.Plan

namespace Vive.Core.Loops

abbrev StepCache := Std.HashMap (Nat × SSA.Value) (Option Linear)

/-- Project only the rate relative to the counted column. Every nonliteral
    origin stays symbolic, even at rate zero, so a varying column times an
    unknown pitch cannot masquerade as a known stride. -/
private def column? (p : CheckedProc) (r : Region) (counter : SSA.Value) :
    Query.Lookup StepCache Linear := fun v => do
  if let .literal n := v then return .answer (some ⟨none,0,n⟩)
  if invariant r v then return .answer (some (moving 0))
  if v == counter then return .answer (some (moving 1))
  let .result pc home true := v | return .answer none
  Query.memo (r.header,v) (combine pc home)
where
  moving (n : UInt64) : Linear := ⟨some counter,n,0⟩
  combine (pc home : Nat) : Query.Ask StepCache Linear := do
    let .step (.bin op dst left right) .. := p.graph.sites[pc]!.instruction | return none
    unless dst.home == home do return none
    let some a := left.value? | return none
    let some b := right.value? | return none
    let some x ← Query.read a | return none
    let some y ← (if let .literal n := b then pure (some (⟨none,0,n⟩ : Linear))
      else Query.read b) | return none
    return if x.atom.isNone && y.atom.isNone then x.binary op y
      else if x.scale == 0 && y.scale == 0 then some (moving 0)
      else (x.binary op y).map (fun z => moving z.scale)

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
  let rate ← Query.run (column? p r (.param r.header trip.counter))
    (fun v => Query.save (r.header,v)) (.input index .answer)
  return rate.map fun x => Linear.signed x.scale * trip.step

private structure PackedReads where
  steps : StepCache := {}
  inputs : Query.Cache (Nat × Nat) (Nat × Int) := {}
  paired : Std.HashSet Nat := {}
  deriving Inhabited

/-- Follow the integer payload of a store within one lap. Each subexpression
    needs one representative to recognize a pair when its operands meet. -/
private def PackedReads.input? {p : CheckedProc} (loop : Analysis p)
    (bits : BitDemand.Plan) (k : Nat) (layout : ByteLayout) :
    Query.Lookup PackedReads (Nat × Int) := fun v => do
  let .result pc _ true := v | return .answer none
  unless loop.info.directOwners[pc]? == some k do return .answer none
  let key := (pc,layout.bytes)
  let prior ← modifyGet fun (⟨steps,inputs,paired⟩ : PackedReads) =>
    let (previous,inputs) := inputs.getThenInsertIfNew? key none
    (previous,{steps,inputs,paired})
  if let some previous := prior then return .answer previous
  let job : Query.Ask PackedReads (Nat × Int) := do
    let follow := fun (w : SSA.Word) => if let .use src := w then Query.read src else pure none
    match p.graph.sites[pc]!.instruction with
      | .step (.set _ x) .. => follow x
      | .step (.bin _ _ x y) .. | .step (.scalar _ (.integer _ x y)) .. => do
        let .use a := x | follow y
        let .use b := y | Query.read a
        let left ← Query.read a
        let right ← Query.read b
        if let some (a,sa) := left then
          if let some (b,sb) := right then
            if a != b && sa == sb then Query.perform <| modify fun ⟨steps,inputs,paired⟩ =>
              {steps,inputs,paired := (paired.insert a).insert b}
        pure (left <|> right)
      | _ => do
        unless bits.windows[pc]?.any (·.logical == layout) do return none
        let step ← Query.perform <| modifyGet fun (⟨steps,inputs,paired⟩ : PackedReads) =>
          let (step,steps) := (loop.facts[k]!.readStep? loop.info.regions[k]! pc).run steps
          (step,{steps,inputs,paired})
        return (step.filter (·.natAbs == layout.bytes)).map (pc,·)
  return job .answer

private def PackedReads.remember (layout : ByteLayout) (v : SSA.Value)
    (x : Option (Nat × Int)) (s : PackedReads) : PackedReads :=
  if let .result pc _ _ := v then
    let ⟨steps,inputs,paired⟩ := s
    {steps,paired,inputs := Query.save (pc,layout.bytes) x inputs}
  else s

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
    let .use src := value | continue
    let walk := Query.run (PackedReads.input? loop bits k layout)
      (PackedReads.remember layout) (.input src .answer) (strict := false)
    reads := (walk.run reads).2
  return reads.paired

end Vive.Core.Loops
