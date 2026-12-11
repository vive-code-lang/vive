-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.IR.Operands
import Vive.ControlFlow.Reachable
import Vive.Analysis.Links

namespace Vive.Core.SSA

/-- Resolve a whole chain once. A jump cycle denotes the same infinite
    execution from any of its nodes. No source PC is renumbered. -/
private def jumpTargets (code : Array Core.Instr) : Array Nat := Id.run do
  let mut targets := Array.replicate code.size code.size
  let mut visited := Array.replicate code.size code.size
  for start in [:code.size] do
    if targets[start]! != code.size then continue
    let mut pc := start
    let mut path := []
    while pc < code.size do
      if targets[pc]! != code.size then
        pc := targets[pc]!
        break
      if visited[pc]! == start then break
      visited := visited.set! pc start
      path := pc :: path
      let .jump next := code[pc]! | break
      pc := next
    for src in path do targets := targets.set! src pc
  return targets

/-- Trace copied values back from direct uses. Slot numbers index the
    dependency graph. A cycle unreachable from those uses is dead. -/
private def demanded (decl : Proc) (code : Array Core.Instr) := Id.run do
  let size := decl.args.length + decl.locals.length
  let mut sources : Analysis.Links := Array.replicate size []
  let mut roots := []
  let mut exits := []
  for ins in code do
    match ins with
    | .ret ok =>
      if exits.contains ok then continue
      exits := ok :: exits
      let names := decl.exitNames ok
      for (arg,i) in decl.args.zipIdx do
        if names.contains arg.name then roots := i :: roots
    | .step (.set dst (.reg src)) .. => sources := sources.modify dst (src :: ·)
    | .step (.set _ (.lit _)) .. => pure ()
    | .step op .. =>
      let slot := fun reads role i => if role == .write || role == .clear then reads else i :: reads
      let word := fun reads a => match a with | .reg i => i :: reads | .lit _ => reads
      roots := op.foldOperands roots slot word
    | _ => pure ()
  return ControlFlow.visit sources.neighbors (Array.replicate size false) roots

/-- SSA copies name the same value. Materialize a copy in its allocated
    home only if a primitive, call, return, or another needed copy reads it.
    This includes address-taken inputs and destructive in/out operands. -/
def coalesce (decl : Proc) (code : Array Core.Instr) : Option (Array Core.Instr) := Id.run do
  unless code.any (fun i => i matches .step (.set _ (.reg _)) ..) do return none
  let .ok needed := demanded decl code | return none
  let mut body := code
  let mut changed := false
  for h : pc in [:code.size] do
    if let .step (.set d _) next _ := code[pc] then
      unless needed[d]! do
        body := body.set! pc (.jump next)
        changed := true
  unless changed do return none
  -- Only comparisons need a table of collapsed jump chains.
  unless body.any (fun i => i matches .step (.cmp ..) ..) do return some body
  let targets := jumpTargets body
  for h : pc in [:code.size] do
    if let .step (.cmp ..) yes no := body[pc]! then
      let good := targets[yes]?.getD yes
      if good == targets[no]?.getD no then body := body.set! pc (.jump good)
  return some body

end Vive.Core.SSA
