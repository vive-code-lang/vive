-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Difference.Plan
import Vive.Core.Check.Flow
import Vive.Core.ValueInputs

namespace Vive.Core.Optimizer.ImportBody

/-- A qualifying leaf uses scalar temporaries and caller-owned views. A new
    frame introduces no cleanup, address identity or grant transfer. -/
private def portable (q : CheckedProc) : Bool :=
  q.decl.nativeLeaf.isNone && q.decl.locals.all (fun s => s.ty.isScalar && s.placeHome.isNone && s.byteSource.isNone) &&
    q.decl.args.all (fun a => a.ty.isScalar || a.ty.isByteView) && q.code.all fun
      | .ret _ | .jump _ => true
      | .step op .. => match op with
        | .byteLoad .. | .byteStore .. | .set .. | .len .. | .cmp .. | .bin .. | .select .. => true
        | _ => false
      | _ => false

/-- Project an accessed formal's extent and its incoming index onto a caller.
    This query only selects imports. The ordinary optimizer must establish
    bounds again on the composed checked graph before omitting a test. -/
private def demands (q : CheckedProc) (pc : Nat) (args : Array Nat) : Array GapPlan.Demand := Id.run do
  let mut out := #[]
  for h : i in [:q.code.size] do
    let some a := Access.atInstr q.code[i] | continue
    let some view := args[a.owner]? | continue
    let index ← match a.index with
      | .lit n => pure (.lit n : Core.Arg)
      | .reg j => do
        let some (.input f) := q.graph.valueAt? i j | continue
        let some actual := args[f]? | continue
        pure (.reg actual)
    out := out.push (.indexed pc view index a.width)
  return out

private structure Site where
  pc : Nat
  callee : CheckedProc
  args : Array Nat
  yes : Nat
  no : Nat
  queries : Array GapPlan.Demand

/-- Keep failure and success continuations separate. Rechecking the composed
    frame also accounts for partial writes and independently live caller owners. -/
def atCalls (p : Checked) (caller : CheckedProc) (external : CheckedProc → Bool := fun _ => false) : CheckedProc × List String := Id.run do
  let mut sites := #[]
  for h : pc in [:caller.code.size] do
    let .step (.call n [] args []) yes no := caller.code[pc] | continue
    let some q := p.findProc? n | continue
    if external q then continue
    unless portable q && args.Nodup && (args.zip q.decl.args).all (fun (i,s) => (Check.slotAt caller.decl i).ty == s.ty) do continue
    let queries := demands q pc args.toArray
    unless queries.isEmpty do sites := sites.push (⟨pc,q,args.toArray,yes,no,queries⟩ : Site)
  if sites.isEmpty then return (caller,[])
  let proof := GapPlan.analyze caller (sites.flatMap (·.queries))
  let mut code := caller.code
  let mut lines := caller.decl.body
  let mut locals := caller.decl.locals.toArray
  let mut imported := []
  for site in sites do
    let saved := site.queries.countP proof.proves
    -- Price one shared call and each removed guard against the leaf's work.
    let work := site.callee.code.countP fun ins => ins matches .step ..
    unless saved > 0 && work ≤ site.args.size + saved do continue
    let start := code.size
    let base := caller.decl.args.length + locals.size
    let homes := site.args ++ (List.range' base site.callee.decl.locals.length).toArray
    for (s,i) in site.callee.decl.locals.zipIdx do
      locals := locals.push {s with name := s!"(import {base+i})", binding := none}
    code := code.set! site.pc (.jump start)
    for ins in site.callee.code do
      let next := match ins with
        | .step op yes no =>
          let op := op.mapOperands (fun _ i => homes[i]!) fun
            | .lit n => .lit n | .reg i => .reg homes[i]!
          .step op (yes+start) (no+start)
        | .ret yes => .jump (if yes then site.yes else site.no)
        | .jump j => .jump (start+j)
        | .fault => .fault
      code := code.push next
    lines := lines ++ site.callee.decl.body.map fun l => {location := l.location, content := .text []}
    imported := site.callee.decl.name :: imported
  if imported.isEmpty then return (caller,[])
  let decl := {caller.decl with body := lines, locals := locals.toList}
  let program : Program := {records := p.records, procs := p.procs.map (·.decl)}
  let never := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if !q.code.isEmpty && !q.code.any (· matches .ret false) then some q.decl.name else none
  let .ok (unwind,occupied,forgets) := Check.flow program (ValueInputs.bodyScope decl) code never | return (caller,[])
  return ({CheckedProc.ofFrame decl code unwind occupied caller.graph.calls with implicitForgets := forgets}, imported.eraseDups)

end Vive.Core.Optimizer.ImportBody
