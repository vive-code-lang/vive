-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.ControlFlow.Loops

namespace Vive.Core.Native.Region.Ordered

structure Schedule where
  headers : Std.HashSet Nat := {}
  allLoops : Bool := false
  deriving Inhabited

private def valueIndex (parameters : Std.HashMap SSA.Value Nat) : SSA.Value → Option Nat
  | .result pc _ true => some pc
  | v@(.param ..) => parameters[v]?
  | _ => none

private def sources (op : Op) (callInputs : String → List Nat) : List Nat :=
  match op with
  | .move s _ | .scalar _ (.copy s) | .scalar _ (.bits _ s)
  | .scalar _ (.fromBits _ (.reg s)) | .set _ (.reg s) => [s]
  | .call name _ args [] => (callInputs name).filterMap fun i => args[i]?
  | _ => []

private def intersects (ranks : Array Nat) (lo hi : Nat) : Bool := Id.run do
  let mut a := 0
  let mut b := ranks.size
  while a < b do
    let m := (a + b) / 2
    if ranks[m]! < lo then a := m + 1 else b := m
  return a < ranks.size && ranks[a]! < hi

/-- A loop containing an ordered call and a read/write pair on one view
    may also carry state through memory. Preorder makes each loop an interval.
    The greatest earlier opposite access records every intersecting pair in
    one sweep, including pairs nested inside another loop. -/
private def unknownMemory (p : CheckedProc) (forest : Vive.ControlFlow.LoopForest)
    (marked : Array Bool) (headers : Std.HashSet Nat) : Bool := Id.run do
  if headers.size == forest.loops.size then return false
  let size := p.code.size
  let mut byRank := Array.replicate size size
  for pc in forest.reachable do byRank := byRank.set! forest.rank[pc]! pc
  let mut reads := Array.replicate p.decl.slots.length 0
  let mut writes := reads
  let mut pairs := #[0]
  let mut marks := #[0]
  for rank in [:byRank.size] do
    let pc := byRank[rank]!
    let mut prior := pairs.back!
    if let some (.step op ..) := p.code[pc]? then
      match op with
      | .byteLoad _ view .. =>
        prior := max prior writes[view]!
        reads := reads.set! view (rank + 1)
      | .byteStore view .. =>
        prior := max prior reads[view]!
        writes := writes.set! view (rank + 1)
      | _ => pure ()
    pairs := pairs.push prior
    marks := marks.push (marks.back! + if marked[pc]?.getD false then 1 else 0)
  return forest.loops.any fun l =>
    !headers.contains l.header && marks[l.first]! < marks[l.stop]! && pairs[l.stop]! > l.first

/-- A loop-carried update has a cycle from a header parameter through the
    nominated call and back to a value renewed on a latch. Copies, casts and
    intervening arithmetic preserve that cycle. Independent elementwise calls
    and surrounding row loops retain their usual schedule. -/
def schedule? (p : CheckedProc) (forest : Vive.ControlFlow.LoopForest)
    (marked : String → Bool) (callInputs : String → List Nat) : Option Schedule := do
  if forest.loops.isEmpty then return {}
  let nominated := p.code.map fun
    | .step (.call name ..) .. => marked name
    | _ => false
  let count := p.code.size
  let params := p.graph.parameters
  let mut numbers : Std.HashMap SSA.Value Nat := {}
  for h : i in [:params.size] do numbers := numbers.insert params[i].value (count + i)
  let index := valueIndex numbers
  let mut dependencies := Array.replicate (count + params.size) []
  for pc in forest.reachable do
    let .step op .. := p.code[pc]! | continue
    let inputs := (sources op callInputs).filterMap fun i => (p.graph.valueAt? pc i).bind index
    dependencies := dependencies.set! pc inputs
  for h : i in [:params.size] do
    dependencies := dependencies.set! (count + i) (params[i].inputs.filterMap index)
  let components ← Vive.ControlFlow.components? dependencies
  let ranges := Std.HashMap.ofList (forest.loops.toList.map fun l => (l.header, (l.first,l.stop)))
  let mut latches := Array.replicate count []
  for pc in forest.reachable do
    for (target, exit) in SSA.successors p.code[pc]! do
      if let some (lo, hi) := ranges[target]? then
        if lo ≤ forest.rank[pc]! && forest.rank[pc]! < hi then
          latches := latches.modify target (SSA.Edge.from pc exit :: ·)
  let mut headers : Std.HashSet Nat := {}
  for group in components do
    let ranks := (group.filterMap fun i =>
      if i < count && nominated[i]! then some forest.rank[i]! else none).toArray.qsort (· < ·)
    if ranks.isEmpty then continue
    let members := Std.HashSet.ofList group
    for i in group do
      if i < count then continue
      let phi := params[i - count]!
      let .param header _ := phi.value | continue
      let some (lo,hi) := ranges[header]? | continue
      if !intersects ranks lo hi then continue
      let renewed := latches[header]!.any fun edge => Id.run do
        let incoming := phi.onEdge edge
        let internal := match incoming with
          | .result pc .. | .param pc _ => lo ≤ forest.rank[pc]! && forest.rank[pc]! < hi
          | _ => false
        return internal && incoming != phi.value && (index incoming).any members.contains
      if renewed then headers := headers.insert header
  guard (!unknownMemory p forest nominated headers)
  return ⟨headers, !headers.isEmpty && headers.size == forest.loops.size⟩

end Vive.Core.Native.Region.Ordered
