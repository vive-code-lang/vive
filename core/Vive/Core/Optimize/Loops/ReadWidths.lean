-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.BitDemand.Plan

namespace Vive.Core.Loops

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
