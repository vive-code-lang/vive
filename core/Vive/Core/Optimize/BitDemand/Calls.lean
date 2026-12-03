-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Proposals

namespace Vive.Core.BitDemand

private abbrev Masks := Array Mask
private abbrev Names := Std.HashMap String (List String)

private structure Outputs where
  success : Masks
  refusal : Masks
  deriving BEq, Inhabited

private def merge (a b : Masks) : Masks := a.mapIdx fun i n => n ||| b[i]!

private structure Edges where
  callers : Names := {}
  callees : Names := {}
  exposed : Std.HashSet String := {}

private def edges (g : Checked) (candidates : Std.HashMap String CheckedProc) (root : String) : Edges := Id.run do
  let mut edges : Edges := {exposed := Std.HashSet.ofList (root :: g.residentEdits.map (·.2.target))}
  for p in g.procs do
    let name := p.decl.name
    for ins in p.code do
      match ins with
      | .step (.call callee types _ windows) .. =>
        unless candidates.contains callee do continue
        if candidates.contains name && types.isEmpty && windows.isEmpty then
          let callers := edges.callers.alter callee (fun old => some (name :: old.getD []))
          let callees := edges.callees.alter name (fun old => some (callee :: old.getD []))
          edges := {edges with callers,callees}
        else edges := {edges with exposed := edges.exposed.insert callee}
      | _ => pure ()
  return edges

/-- A connected checked call graph shares one mask per exit and formal.
    Foreign observers, callback entries and call windows form opaque boundaries.
    Only a component containing a wide read runs.
    Exhausting the stabilization budget discards every provisional mask. -/
private def collected (g : Checked) (root : String) (formals : Formals) : Collected g formals := Id.run do
  let wide := g.procs.filter hasWide
  if wide.isEmpty then return .empty
  let fallback := fun _ => Collected.mk (batch wide formals) (g := g) (args := formals) (fun _ _ h => .fallback h)
  if g.procs.length == 1 || g.procs.any (fun p => p.code.any fun i => i matches .step .joinStart ..) then return fallback ()
  let candidates := candidates g
  let graph := edges g candidates root
  let mut active : Std.HashSet String := {}
  let mut todo := wide.filterMap fun p => if candidates.contains p.decl.name then some p.decl.name else none
  while true do
    let name :: rest := todo | break
    todo := rest
    if active.contains name then continue
    active := active.insert name
    todo := graph.callers.getD name [] ++ graph.callees.getD name [] ++ todo
  let wideNames := Std.HashSet.ofList (wide.map (·.decl.name))
  let mut inputs : Inputs := {}
  let mut outputs : Std.HashMap String Outputs := {}
  let mut plans := Collected.empty (g := g) (args := formals)
  let mut budget := 0
  for name in active do
    let p := candidates.get! name
    let n := p.decl.args.length
    inputs := inputs.insert name (Array.replicate n 0)
    let external := graph.exposed.contains name || !(graph.callers.contains name)
    let m : Masks := Array.replicate n (if external then 0xffffffffffffffff else 0)
    outputs := outputs.insert name ⟨m,m⟩
    budget := budget + 12*p.code.size
  todo := active.toList
  let mut queued := active
  while true do
    let name :: rest := todo | break
    todo := rest
    queued := queued.erase name
    let p := candidates.get! name
    if p.code.size > budget then return fallback ()
    budget := budget-p.code.size
    let out := outputs.get! name
    let exitMask : Exits := fun ok i => (if ok then out.success else out.refusal)[i]!
    let result := observe p (formals name) inputs exitMask (wideNames.contains name)
    if wideNames.contains name then plans := plans.insert name result.plan (.observed ..)
    let mut again := []
    let need := merge (inputs.get! name) result.arguments
    if need != inputs.get! name then
      inputs := inputs.insert name need
      again := graph.callers.getD name []
    for site in result.calls do
      let old := outputs.get! site.callee
      let more := Outputs.mk (merge old.success site.onSuccess) (merge old.refusal site.onRefusal)
      if more != old then
        outputs := outputs.insert site.callee more
        again := site.callee :: again
    for n in again do
      unless queued.contains n do
        queued := queued.insert n
        todo := n :: todo
  for h : p in wide do
    unless active.contains p.decl.name do
      plans := plans.insert p.decl.name (analyze p (formals p.decl.name)) (.single (List.mem_filter.mp h).1)
  return plans

def program (g : Checked) (root : String) (formals : Formals) : Plans :=
  (collected g root formals).plans

theorem issued (hit : (program g root formals)[name]? = some v) : Issued g formals name v :=
  (collected g root formals).issued name v hit

end Vive.Core.BitDemand
