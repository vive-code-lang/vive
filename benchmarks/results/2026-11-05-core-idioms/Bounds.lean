import Vive.Compiler.Load
import Vive.Core.FixedBytePlan
import Vive.Core.Difference.Plan

open Vive.Core

/-- Replay the legacy and current planners on the same admitted procedures.
    See the adjacent README for building the legacy observer in a study checkout. -/
def main (files : List String) : IO Unit := do
  let mut seen : Std.HashSet (String × String) := {}
  let mut admitted := 0
  let mut refused := 0
  let mut previous := 0
  let mut missed := 0
  for file in files do
    let some program ← (do return some (← Vive.Compiler.load file)) <|> pure none
      | IO.println s!"admission refused {file}"; refused := refused + 1; continue
    admitted := admitted + 1
    for proc in program.procs do
      let name := (proc.decl.origin,proc.decl.name)
      if seen.contains name then continue
      seen := seen.insert name
      let legacy := FixedBytes.analyze proc
      if legacy.isEmpty then continue
      let gaps := GapPlan.planAccesses proc
      for (ins,pc) in proc.code.toList.zipIdx do
        let some a := Optimizer.Access.atInstr ins | continue
        if a.kind != .bytes then continue
        let known := match a.index with
          | .lit i => legacy.admits pc a.owner (i.toNat + a.width)
          | .reg i => legacy.admitsIndex pc a.owner i a.width
        unless known do continue
        previous := previous + 1
        unless (GapPlan.access pc ins).any gaps.proves do
          missed := missed + 1
          IO.println s!"miss {file} {proc.decl.name} pc={pc}"
  IO.println s!"{admitted} admitted, {refused} refused, {seen.size} procedures, {previous} legacy decisions, {missed} misses"
  unless missed == 0 do throw (IO.userError "lost a byte bound")
