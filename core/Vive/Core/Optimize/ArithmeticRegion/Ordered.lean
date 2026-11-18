-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow
import Vive.Core.IR.Program
import Vive.Core.SSA.Substitution
import Vive.ControlFlow.Loops

namespace Vive.Core.Optimizer.ArithmeticRegion.Ordered

structure Schedule where
  headers : Std.HashSet Nat := {}
  deriving Inhabited

/-- Byte stores are SSA updates of the view, so memory recurrences through
    one view are already explicit. When views may overlap, connect all loads
    to all stores via one shared storage node. -/
private def components? (p : CheckedProc) (separate : Bool) : Option (Array Nat) := do
  let sites := p.graph.sites
  let params := p.graph.parameters
  let storage := sites.size + params.size
  let mut indices : Std.HashMap SSA.Value Nat := {}
  for h : i in [:params.size] do
    indices := indices.insert params[i].value (sites.size + i)
  -- Admitted ambient callees keep every input. Restore its incoming SSA
  -- identity so an invariant argument reused by a map is not a recurrence.
  let aliases := p.graph.retainedValues fun name =>
    List.range (p.graph.calls[name]!.size - 1)
  let index := fun (value : SSA.Value) => match aliases.resolve value with
    | .result pc .. => some pc
    | v@(.param ..) => indices[v]?
    | _ => none
  let mut edges := Array.replicate (storage + 1) []
  for h : pc in [:sites.size] do
    let inputs := sites[pc].homes.filterMap fun (v,_) => index v
    edges := edges.set! pc inputs
    unless separate do
      match p.code[pc]! with
      | .step (.byteLoad ..) .. => edges := edges.set! pc (storage :: inputs)
      | .step (.byteStore ..) .. => edges := edges.modify storage (pc :: ·)
      | _ => pure ()
  for h : i in [:params.size] do
    edges := edges.set! (sites.size + i) (params[i].inputs.filterMap index)
  let mut component := Array.replicate edges.size 0
  for group in ← Vive.ControlFlow.components? edges do
    for i in group do component := component.set! i group.head!
  return component

/-- A recurrence through a marked call shares a dependence cycle with a
    loop header parameter. Test whether the call is in that loop by its
    position in forest order. At the end of each loop's interval, the latest
    marked site per component suffices even for nested loops. -/
def schedule? (p : CheckedProc) (forest : Vive.ControlFlow.LoopForest)
    (marked : String → Bool) (admittedByteLoans := false) : Option Schedule := do
  if forest.loops.isEmpty then return {}
  let component ← components? p admittedByteLoans
  let mut params := Array.replicate p.code.size []
  let parameters := p.graph.parameters
  for h : i in [:parameters.size] do
    if let .param header _ := parameters[i].value then
      params := params.modify header (component[p.code.size + i]! :: ·)
  let mut closing := Array.replicate (forest.order.size + 1) []
  for loop in forest.loops do closing := closing.modify loop.stop (loop :: ·)
  let mut latest := Array.replicate component.size 0
  let mut headers : Std.HashSet Nat := {}
  for h : rank in [:forest.order.size] do
    let pc := forest.order[rank]
    let pos := rank + 1
    if let .step (.call name ..) .. := p.code[pc]! then
      if marked name then latest := latest.set! component[pc]! pos
    for loop in closing[pos]! do
      if params[loop.header]!.any (fun c => latest[c]! > loop.first) then
        headers := headers.insert loop.header
  return ⟨headers⟩

end Vive.Core.Optimizer.ArithmeticRegion.Ordered
