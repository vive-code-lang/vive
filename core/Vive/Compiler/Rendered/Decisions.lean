-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private def jump? (q : CheckedProc) (w : Worker) (plan : Workers.Bounds q) (pc : Nat) : Option Nat := do
  let .step (.cmp cmp a b) y n ← q.code[pc]? | none
  let block ← w.fetch (C.label pc)
  let dest ← if block = Workers.jump y then some y else if block = Workers.jump n then some n else none
  guard (Workers.decided plan pc cmp a b y n != some dest)
  return dest

private def compact (f : Group.Member p texts) : Option CheckedProc := Id.run do
  let bounds := Workers.bounds f.proc
  let mut code := f.proc.code
  let mut changed := false
  for pc in f.pcs do
    if let some dst := jump? f.proc f.worker bounds pc then
      code := code.set! pc (.jump dst)
      changed := true
  return if changed then some {f.proc with graph := SSA.physical code f.proc.graph.calls, excludesExplicitFault := false} else none

def propose (p : Checked) (root symbol : String) (unit : C.TranslationUnit) : Option Checked := do
  let members ← (Group.gather p unit.definitions root symbol).toOption
  let updated := members.filterMap compact
  guard (!updated.isEmpty)
  let index := Std.HashMap.ofList <| updated.map fun q => (q.decl.name,q)
  return {p with procs := p.procs.map fun q => index.getD q.decl.name q}

def arguments (graph : Checked) (root : String) (choices : List Optimization.Worker) : List Optimization.Worker :=
  let inputs := Loops.Inputs.build graph root
  graph.procs.map fun q =>
    let name := q.decl.name
    let worker := (choices.find? (·.name == name)).getD (.ordinary name)
    let params := (inputs.arguments name).toList.zipIdx.filterMap fun (v,i) => v.map (i,·)
    {worker with parameters := (worker.parameters ++ params).eraseDups}

/-- Reconstruct from the actual supplied definitions, optionally recovering
    jumps left after specializing a comparison. -/
def Derived (optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (graph : Checked) :=
  let g := Literals.candidate optimized root symbol unit
  g = graph ∨ propose g root symbol unit = some graph

end Vive.Compiler.Rendered.Decisions
