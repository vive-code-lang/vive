-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Access
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site
import Vive.Analysis.SavedSlots
import Vive.Analysis.SilentReturns

namespace Vive.Core.Optimizer

open Vive.Analysis

private def reachable (p : Checked) (root : String) : Result Checked := do
  let byName := Std.HashMap.ofList (p.procs.map fun q => (q.decl.name,q))
  let instances ← (ProcInstance.mk root []).reachableFrom fun at_ => do
    let some q := byName[at_.name]? | throw s!"unknown procedure '{at_.name}'"
    p.selectCallees (← q.calleesAt (q.decl.params.zip at_.types))
  let live := Std.HashSet.ofList (instances.map (·.name))
  return {p with procs := p.procs.filter fun q => live.contains q.decl.name}

private def savedSlots (p : Checked) (ids : Std.HashMap String Nat) (root : String) (fresh : Bool) : SavedSlots.Plan := Id.run do
  let mut seeds : SavedSlots.Slots := {}
  for (q,id) in p.procs.zipIdx do
    if !fresh && q.decl.name == root then
      for i in [:q.decl.args.length] do seeds := seeds.insert (id,i)
    for ins in q.code do
      if let .step (.bank (.save s _)) .. := ins then seeds := seeds.insert (id,s)
  if seeds.isEmpty then return .marked {}
  let mut aliases : SavedSlots.Adjacent := {}
  for (q,id) in p.procs.zipIdx do
    for ins in q.code do
      match ins with
      | .step (.move s d) .. => aliases := SavedSlots.connect aliases (id,s) (id,d)
      | .step (.call name _ args _) .. =>
        for (a,i) in args.zipIdx do aliases := SavedSlots.connect aliases (id,a) (ids.get! name,i)
      | _ => pure ()
  return SavedSlots.closure seeds aliases

/-- A jump or a tail transfer performs no work before its callee. Other
    instructions can have observable effects even when their return is known. -/
private def silentReturns (p : Checked) : Std.HashMap String Bool := Id.run do
  unless p.procs.any (fun q => Parallel.hasGate q) do return {}
  let procs := p.procs.toArray
  let ids := Std.HashMap.ofList (p.procs.zipIdx.map fun (q,id) => (q.decl.name,id))
  let graph : SilentReturns.Graph := fun (id,pc) => do
    let q ← procs[id]?
    match ← q.code[pc]? with
    | .ret ok => some (.ret ok)
    | .jump dst => some (.jump dst)
    | .step (.call name _ _ []) .. =>
      guard q.decl.body[pc]!.tailCall
      return .tail (← ids[name]?)
    | _ => none
  let results := SilentReturns.entries procs.size graph
  return Std.HashMap.ofList ((p.procs.zip results.toList).filterMap fun (q,b) => b.map (q.decl.name, ·))

private def setBit (mask i : Nat) (on : Bool) :=
  if on then mask ||| (1 <<< i) else if mask.testBit i then mask ^^^ (1 <<< i) else mask

/-- Entry formals can carry saves from callers. Private banks start empty.
    The failure of a restore establishes that its own bank is empty. -/
private def restoreStates (q : CheckedProc) (initial : Nat) (possible : Nat → Bool) :=
  forward q.code.size initial (· ||| ·) fun pc mask =>
    match q.code[pc]! with
    | .step (.bank (.restore _ s)) yes no =>
      (if mask.testBit s then [(yes,mask)] else []) ++ [(no,setBit mask s false)]
    | ins => Instr.edges ins mask fun op _ =>
      match op with
      | .bank (.save s _) => setBit mask s true
      | .bank .cleanup => 0
      | .move a b => setBit (setBit mask a (mask.testBit b)) b (mask.testBit a)
      | .call _ _ args _ => args.foldl (fun out a => setBit out a (possible a)) mask
      | _ => mask

private def refine (q : CheckedProc) (possible : Nat → Bool) (freshEntry : Bool)
    (returns : Std.HashMap String Bool) : Result (Option CheckedProc) := do
  let hasRestore := q.code.any fun i => i matches .step (.bank (.restore ..)) ..
  if !hasRestore && !Parallel.hasGate q then return none
  let initial := if freshEntry then 0 else
    (List.range q.decl.args.length).foldl (fun m i => setBit m i (possible i)) 0
  let states := if hasRestore then (restoreStates q initial possible).getD #[] else #[]
  let mut code := q.code
  let mut changed := false
  for pc in [:code.size] do
    match code[pc]! with
    | .step (.bank (.restore _ s)) _ no =>
      if !possible s || (states[pc]?).join.any (fun mask => !mask.testBit s) then
        code := code.set! pc (.jump no)
        changed := true
    | .step .joinStart .. =>
      let site ← Parallel.site q pc
      let l := returns[site.left.name]?
      let r := returns[site.right.name]?
      if l.isNone && r.isNone then continue
      let target := fun left right => site.continuation (l.getD left) (r.getD right)
      for (at_,left) in [(site.rightYes,true),(site.rightNo,false)] do
        let .step op yes no := code[at_]! | unreachable!
        let y := target left true
        let n := target left false
        if y != yes || n != no then
          code := code.set! at_ (.step op y n)
          changed := true
      -- A total fork has no source-level dispatch refusal. Its synthetic
      -- failure label must not retain an otherwise unreachable continuation.
      if q.decl.body[pc]!.totalFork && site.unstarted != target false false then
        code := code.set! pc (.step .joinStart site.leftPC (target false false))
        changed := true
    | _ => pure ()
  if changed then return some (← prune (q.withCode code)) else return none

structure CallPlan where
  graph : Checked
  saved : Std.HashMap String (List Nat)
  silent : Std.HashMap String Bool

private def sweep (root : String) (fresh : Bool) (graph : Checked) (fuel : Nat) : Result CallPlan := do
  let ids := Std.HashMap.ofList ((graph.procs.map (·.decl.name)).zipIdx)
  let saved := savedSlots graph ids root fresh
  let silent := silentReturns graph
  let freshRoot := fresh && !graph.procs.any (fun q => q.code.any fun
    | .step (.call name ..) .. => name == root | _ => false)
  if let remaining + 1 := fuel then
    let mut changed := false
    let mut procs := #[]
    for (q,id) in graph.procs.zipIdx do
      let next ← refine q (saved.mayHold id) (q.decl.name == root && freshRoot) silent
      changed := changed || next.isSome
      procs := procs.push (next.getD q)
    if changed then return ← sweep root fresh (← reachable {graph with procs := procs.toList} root) remaining
  return ⟨graph,Std.HashMap.ofList (graph.procs.zipIdx.map fun (q,id) =>
    (q.decl.name,(List.range q.decl.slots.length).filter (saved.mayHold id))),silent⟩

/-- Pruning a continuation can remove the last save that reaches another
    procedure. Recompute the call graph until every retained edge is stable. -/
def calls (program : Checked) (root : String) (fresh : Bool) : Result CallPlan := do
  let graph ← reachable program root
  sweep root fresh graph (graph.procs.foldl (fun n q => n + q.code.size) 0)

end Vive.Core.Optimizer
