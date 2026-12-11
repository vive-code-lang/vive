-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Entries
import Vive.Analysis.NameIndex
import Vive.Analysis.Unique
import Vive.Core.SSA.Physical
import Vive.Compiler.Rendered.Literals
import Vive.Compiler.Optimization.Arguments
import Vive.Core.Optimize.Loops.Inputs

/-! Propose a folded comparison when the emitted label is a direct
    jump to one of its two successors. Constant actuals are hints for
    the independent optimizer certificate. It must prove each hinted
    literal at every call before using it in the callee. -/
namespace Vive.Compiler.Rendered.Decisions
open Core Native.ScalarC Vive.C.Scalar

private def jump? (q : CheckedProc) (go : Nat → Nat → Bool) (plan : Workers.Bounds q) (pc : Nat) : Option Nat := do
  let .step (.cmp cmp a b) y n ← q.code[pc]? | none
  let dest ← if go pc y then some y else if go pc n then some n else none
  guard (Workers.decided plan pc cmp a b y n != some dest)
  return dest

def edges (q : CheckedProc) (sites : List Nat) (go : Nat → Nat → Bool) : Option CheckedProc := Id.run do
  let bounds := Workers.bounds q
  let mut code := q.code
  let mut changed := false
  for pc in sites do
    if let some dst := jump? q go bounds pc then
      code := code.set! pc (.jump dst)
      changed := true
  return if changed then some {q with graph := SSA.physical code q.graph.calls, excludesExplicitFault := false} else none

private def compact (f : Group.Member p texts) :=
  edges f.proc f.pcs (fun pc dst => decide (f.worker.fetch (C.label pc) = some (Workers.jump dst)))

def substitute (p : Checked) (updated : List CheckedProc) : Option Checked := do
  guard (!updated.isEmpty)
  let index := Std.HashMap.ofList <| updated.map fun q => (q.decl.name,q)
  return {p with procs := p.procs.map fun q => index.getD q.decl.name q}

def propose (p : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (index := Literals.scalarWorkers unit) : Option Checked := do
  let members ← (Group.gather p unit.definitions root symbol index.get).toOption
  substitute p (members.filterMap compact)

def arguments (graph : Checked) (root : String) (choices : List Optimization.Worker) : List Optimization.Worker :=
  let inputs := Loops.Inputs.build graph root
  let workers := Analysis.NameIndex.first Optimization.Worker.name choices
  graph.procs.map fun q =>
    let name := q.decl.name
    let worker := (workers.get name).getD (.ordinary name)
    let params := Analysis.Indexed.entries (inputs.arguments name) id
    {worker with parameters := Analysis.unique (worker.parameters ++ params)}

/-- Reconstruct from the actual supplied definitions, optionally recovering
    jumps left after specializing a comparison. -/
def Derived (optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (graph : Checked) :=
  let g := Literals.candidate optimized root symbol unit
  g = graph ∨ propose g root symbol unit = some graph

end Vive.Compiler.Rendered.Decisions
