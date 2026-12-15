-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Reader
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth

/-! Potential specializations of a direct call, before its type arguments are fixed. -/
namespace Vive.Core.TypeGrowth

abbrev Call := String × List Ty

/-- Late-bound implementations can contribute additional parameter arcs. -/
def routes (p : Checked) := p.methods.filter fun (_,row) => !row.receivers.isEmpty || !row.families.isEmpty

/-- An open receiver can supply every type parameter of its constructor. -/
def family (source : Ty) (entry : String × InterfaceImpl) : Call :=
  let (name,impl) := entry
  let args := match source with
    | .named n xs => if n == name then xs else []
    | .var _ => List.replicate impl.params.length source
    | _ => []
  (impl.target,args)

def receiver (source : Ty) (tail : List Ty) (entry : Ty × String) : Option Call :=
  (source.receiverBindings? entry.1).map fun fixed => (entry.2,TypeBindings.substTuple tail fixed)

@[inline] def alternatives (rows : MethodTable) (c : Call) :=
  match rows.lookup c.1, c.2.head? with
  | some row, some source =>
    if (row.targets.lookup c.2).isSome then [] else
      row.families.map (family source) ++ row.receivers.filterMap (receiver source c.2.tail)
  | _,_ => []

def recipes (p : Checked) (c : Call) := c :: alternatives (routes p) c

@[macro_inline] def addCall (reader : InstanceReader) (caller : String) (edges : List Edge) (call : Call) :
    Result (List Edge) := do
  let callee ← reader.procedure call.1
  return add edges caller call.1 callee.decl.params call.2

end Vive.Core.TypeGrowth

namespace Vive.Core

/-- Parameter constraints from direct and late-bound call sites, in diagnostic order. -/
@[inline] def Checked.nativeEdges (p : Checked) : Result (List TypeGrowth.Edge) :=
  let reader := p.instanceReader
  let rows := TypeGrowth.routes p
  p.procs.foldlM (init := []) fun edges caller => do
    let sites ← caller.callSites
    sites.foldlM (init := edges) fun edges site => do
      let edges ← TypeGrowth.addCall reader caller.decl.name edges site
      let more := TypeGrowth.alternatives rows site
      if more.isEmpty then return edges
      more.foldlM (init := edges) fun es c => TypeGrowth.addCall reader caller.decl.name es c

/-- Inspect the operands of calls outside the executable instruction graph. -/
@[inline] def CheckedProc.unreachableCalls (q : CheckedProc)
    (keep : String → List Ty → List Nat → Bool) : List TypeGrowth.Call := Id.run do
  let .ok flow := q.bodyFlow | return []
  if flow.allReachable then return []
  let mut calls := []
  for h : pc in [:flow.live.size] do
    if flow.live[pc] then continue
    if let .step (.call name ts args _) .. := q.code[pc]! then
      if keep name ts args then calls := (name,ts) :: calls
  return calls

def CheckedProc.unreachableGenerics (q : CheckedProc) : List TypeGrowth.Call :=
  q.unreachableCalls fun _ ts _ => !ts.isEmpty

/-- Unreachable calls within a growing parameter cycle. Every such
    cycle crosses at least one unreachable edge, because the executable
    calls already passed the specialization check. -/
def Checked.unreachableGrowth (p : Checked) : Std.HashSet (String × ProcInstance) := Id.run do
  let rows := TypeGrowth.routes p
  -- A plain parameter or a closed type introduces no growing edge.
  let nested := fun (ts : List Ty) => ts.any fun t => !(t matches .var _) && !TypeGrowth.isGround t
  if rows.isEmpty && !p.procs.any (fun q => !q.decl.params.isEmpty &&
      (q.decl.callback.any (nested ·.2) || q.code.any fun ins => match ins with
        | .step (.call _ ts ..) .. => nested ts
        | _ => false)) then return {}
  let bodies := p.instanceReader
  let mut tagged := []
  for q in p.procs do
    let caller := q.decl.name
    for site in q.unreachableGenerics do
      let origin := (caller,ProcInstance.mk site.1 site.2)
      for call in site :: TypeGrowth.alternatives rows site do
        if let some d := bodies.find? call.1 then
          for e in TypeGrowth.add [] caller call.1 d.decl.params call.2 do
            tagged := (e,origin) :: tagged
  if tagged.isEmpty then return {}
  let es := tagged.map Prod.fst ++ p.nativeEdges.toOption.getD []
  unless es.any TypeGrowth.Edge.grows do return {}
  let ids := TypeGrowth.index es
  let trees := (Vive.ControlFlow.components? (TypeGrowth.graph ids es)).get!
  let out := TypeGrowth.labels ids.size trees
  let group := fun (v : TypeGrowth.Vertex) => out[ids[v]!]!
  let cycles := Std.HashSet.ofList (es.filterMap fun e =>
    if TypeGrowth.bad ids out e then some (group e.src) else none)
  return tagged.foldl (fun seen (e,site) =>
    if cycles.contains (group e.src) && group e.src == group e.dst then seen.insert site else seen) {}

end Vive.Core
