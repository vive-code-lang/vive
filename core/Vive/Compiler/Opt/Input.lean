-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Opt.Selection
import Vive.Compiler.Opt.Report
import Vive.Core.SSA.Print

namespace Vive.Compiler.Opt
open Core

/-- A shortest path to reachable strict arithmetic in the selected graph.
    Reverse paths share their tails. Only the returned path is serialized. -/
private def defaultFPPath (g : Checked) (root : String) : Result (List FPSite) := do
  let workers := g.proceduresByName
  let mut seen : Std.HashSet String := {root}
  let mut queue : Array (String × List FPSite) := #[(root,[])]
  for i in [:workers.size] do
    let some (name,path) := queue[i]? | break
    let p := workers[name]!
    let lines := p.decl.body
    let site := fun (pc : Option Nat) (operation : String) =>
      let line := pc.bind fun k => lines[k]?
      {procedure := p.decl.sourceName, location := (line.map (·.location)).getD p.decl.location,
       operation, pc : FPSite}
    if let some (.linked w) := p.decl.nativeLeaf then
      if w.fp then return (site none "compiled dependency" :: path).reverse
    if let some (callee,_) := p.decl.callback then
      unless p.decl.foreignMode.establishesDefault || seen.contains callee do
        seen := seen.insert callee
        queue := queue.push (callee, site none "callback" :: path)
    for (ins,pc) in ← p.reachable do
      match ins with
      | .step (.scalar _ op) .. =>
        if op.arithmetic then
          let words := (lines[pc]?.map (·.words)).getD []
          return (site (some pc) (String.intercalate " " words) :: path).reverse
      | .step (.call callee ..) .. =>
        unless seen.contains callee do
          seen := seen.insert callee
          queue := queue.push (callee, site (some pc) "call" :: path)
      | _ => pure ()
  return []

def Selection.report (s : Selection) (stage : String) (p : CheckedProc) (pcs : Option (List Nat)) : Report :=
  let ssa := match pcs with
    | some sites => p.graph.formatSites p.decl sites
    | none => p.graph.format p.decl
  {stage, worker := s.worker, instances := s.instances, ssa}

def Selection.input (s : Selection) (site : Option String := none) (withFP := true) : Result Report := do
  let p ← s.graph.procedure s.worker
  let result := s.report "input" p (← selected p site)
  if withFP then return {result with default_fp_path? := some (← defaultFPPath s.graph s.worker)}
  return result

end Vive.Compiler.Opt
