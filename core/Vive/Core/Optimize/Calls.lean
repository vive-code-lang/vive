-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Calls.Facts
import Vive.Core.Optimize.CallPlan
import Vive.Core.Optimize.Prune
import Vive.Core.Instantiation.Reader
import Vive.Analysis.Flow.Solver

namespace Vive.Core.Optimizer

open Vive.Analysis

def Calls.reachable (p : Checked) (root : String) : Result Checked := do
  let instances ← p.instancesFrom ((p.unitEntries root).map fun n => ⟨n,[]⟩)
  let live := Std.HashSet.ofList (instances.map (·.name))
  return {p with procs := p.procs.filter fun q => live.contains q.decl.name}

private def setBit (mask : BitMask) (i : Nat) (on : Bool) : BitMask :=
  if on then mask ||| BitMask.bit i else mask.without (BitMask.bit i)

private def propagate (ins : Instr) (mask : BitMask) (possible : Nat → Bool) :=
  Instr.edges ins mask fun op _ =>
    match op with
    | .bank (.save s _) => setBit mask s true
    | .bank .cleanup => 0
    | .move a b => setBit (setBit mask a (mask.contains b)) b (mask.contains a)
    | .call _ _ args _ => args.foldl (fun out a => setBit out a (possible a)) mask
    | _ => mask

/-- Entry formals can carry saves from callers. Private banks start empty.
    The failure of a restore establishes that its own bank is empty. -/
private def restoreStates (q : CheckedProc) (initial : BitMask) (possible : Nat → Bool) :=
  forward q.code.size initial (· ||| ·) fun pc mask =>
    match q.code[pc]! with
    | .step (.bank (.restore _ s)) yes no =>
      (if mask.contains s then [(yes,mask)] else []) ++ [(no,setBit mask s false)]
    | ins => propagate ins mask possible

def Calls.refine (q : CheckedProc) (possible : Nat → Bool) (freshEntry : Bool)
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
      if !possible s || (states[pc]?).join.any (fun mask => !mask.contains s) then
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
    | _ => pure ()
  if changed then return some (q.withCode (← pruneCode code)) else return none

def Calls.sweep (root : String) (fresh : Bool) (graph : Checked) (fuel : Nat) : Result CallPlan := do
  let facts := Calls.analyze graph root fresh
  if let remaining + 1 := fuel then
    if facts.restores || facts.joined then
      let mut changed := false
      let mut procs := #[]
      for (q,id) in graph.procs.zipIdx do
        let next ← Calls.refine q (facts.saves.mayHold id) (q.decl.name == root && facts.freshRoot) facts.silent
        changed := changed || next.isSome
        procs := procs.push (next.getD q)
      if changed then return ← Calls.sweep root fresh (← Calls.reachable {graph with procs := procs.toList} root) remaining
  return ⟨graph,facts.masks graph,facts.silent⟩

/-- Pruning a continuation can remove the last save that reaches another
    procedure. Recompute the call graph until every retained edge is stable. -/
def calls (program : Checked) (root : String) (fresh : Bool) : Result CallPlan := do
  let graph ← Calls.reachable program root
  Calls.sweep root fresh graph (graph.procs.foldl (fun n q => n + q.code.size) 0)

end Vive.Core.Optimizer
