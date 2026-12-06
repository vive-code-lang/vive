-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Core.SSA.Build
import Vive.Core.Difference.Plan
import Vive.Core.Check.Flow
import Vive.Core.ValueInputs

namespace Vive.Core.Optimizer.ImportBody

/-- A package already has a procedure index. Share its recheck context across
    units, constructing it only when a call actually changes. -/
structure Sources where
  records : List Record
  procs : Std.HashMap String CheckedProc
  never : Thunk (Std.HashSet String)

def Sources.build (p : Checked) (byName : Std.HashMap String CheckedProc) : Sources :=
  ⟨p.records, byName, Thunk.mk fun _ => Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if !q.code.isEmpty && !q.code.any (· matches .ret false) then some q.decl.name else none⟩

/-- Substitute a checked insertion when it consumes its item on success
    and returns all inputs on refusal. There is no fresh output, local
    cleanup or independent computation to move into the caller. -/
def insertion? (q : CheckedProc) : Option Op := do
  guard (q.code.size == 3 && !q.decl.cold && q.decl.nativeLeaf.isNone &&
    q.decl.locals.isEmpty && q.implicitForgets.isEmpty)
  let .step op yes no ← q.code[0]? | none
  guard ((q.code[yes]? matches some (.ret true)) && (q.code[no]? matches some (.ret false)))
  let item ← match op with
    | .put _ i | .sput _ _ i => some i
    | _ => none
  guard (q.decl.args.zipIdx.all fun (s,i) =>
    s.live && q.decl.liveOnExit false s && q.decl.liveOnExit true s == (i != item))
  return op

private def remap (op : Op) (homes : Array Nat) : Op :=
  op.mapOperands (fun _ i => homes[i]!) fun
    | .lit n => .lit n | .reg i => .reg homes[i]!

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

/-- Fold a pure in-place table read when the caller already knows its
    input. Refusal preserves the slot, just as the checked lookup does. -/
def constantRead? (p : CheckedProc) (table : WordTable) (pc : Nat)
    (args : List Nat) (yes no : Nat) : Option Instr := do
  let [dst] := args | none
  let .literal index ← p.graph.valueAt? pc dst | none
  return match table.words[index.toNat]? with
    | some value => .step (.set dst (.lit value)) yes yes
    | none => .jump no

/-- Keep failure and success continuations separate. Rechecking the composed
    frame also accounts for partial writes and independently live caller owners. -/
def atCalls (p : Sources) (caller : CheckedProc) (external : CheckedProc → Bool := fun _ => false)
    (table? : CheckedProc → Option WordTable := fun _ => none) : CheckedProc × List String := Id.run do
  let mut sites := #[]
  let mut code := caller.code
  let mut imported := []
  for h : pc in [:caller.code.size] do
    let .step (.call n [] args []) yes no := caller.code[pc] | continue
    let some q := p.procs[n]? | continue
    if external q then continue
    if let some table := table? q then
      if let some read := constantRead? caller table pc args yes no then
        code := code.set! pc read
        imported := n :: imported
      continue
    let insert := insertion? q
    unless insert.isSome || portable q do continue
    unless args.Nodup && (args.zip q.decl.args).all (fun (i,s) => (Check.slotAt caller.decl i).ty == s.ty) do continue
    if let some op := insert then
      code := code.set! pc (.step (remap op args.toArray) yes no)
      imported := n :: imported
      continue
    let queries := demands q pc args.toArray
    unless queries.isEmpty do sites := sites.push (⟨pc,q,args.toArray,yes,no,queries⟩ : Site)
  if sites.isEmpty && imported.isEmpty then return (caller,[])
  let proof := GapPlan.analyze caller (sites.flatMap (·.queries))
  let mut lines := caller.decl.body
  let mut locals := caller.decl.locals.toArray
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
        | .step op yes no => .step (remap op homes) (yes+start) (no+start)
        | .ret yes => .jump (if yes then site.yes else site.no)
        | .jump j => .jump (start+j)
        | .fault => .fault
      code := code.push next
    lines := lines ++ site.callee.decl.body.map fun l => {location := l.location, content := .text []}
    imported := site.callee.decl.name :: imported
  if imported.isEmpty then return (caller,[])
  let decl := {caller.decl with body := lines, locals := locals.toList}
  -- Imported leaves introduce no calls. A frame needs only its direct
  -- signatures for occupancy and loans, even in a large package.
  let .ok calls := caller.callSites | return (caller,[])
  let program : Program := {records := p.records, procs := calls.filterMap fun (n,_) => p.procs[n]?.map (·.decl)}
  let .ok (unwind,occupied,forgets) := Check.flow program (ValueInputs.bodyScope decl) code p.never.get | return (caller,[])
  return ({CheckedProc.ofFrame decl code unwind occupied caller.graph.calls with implicitForgets := forgets}, imported.eraseDups)

end Vive.Core.Optimizer.ImportBody
