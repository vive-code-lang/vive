-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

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

private structure Demand where
  roots : Std.HashSet Nat := {}
  sources : Std.HashMap Nat (List Nat) := {}
  exits : List Bool := []

private def Demand.collect (d : Proc) (s : Demand) (ins : Core.Instr) : Demand := match ins with
  | .ret ok => if s.exits.contains ok then s else
    let names := d.exitNames ok
    let roots := d.args.zipIdx.foldl (init := s.roots) fun roots (arg,i) =>
      if names.contains arg.name then roots.insert i else roots
    {s with roots, exits := ok :: s.exits}
  | .step (.set dst (.reg src)) .. => {s with
      sources := s.sources.alter dst fun old => some ((old.getD []).insert src)}
  | .step (.set _ (.lit _)) .. => s
  | .step op .. =>
    let slot := fun (roots : Std.HashSet Nat) role i =>
      if role == .write || role == .clear then roots else roots.insert i
    let word := fun (roots : Std.HashSet Nat) a => match a with
      | .reg i => roots.insert i | .lit _ => roots
    {s with roots := op.foldOperands s.roots slot word}
  | _ => s

private def Demand.live (d : Demand) : Std.HashSet Nat := Id.run do
  let mut needed := d.roots
  let mut todo := needed.toList
  while !todo.isEmpty do
    let i :: rest := todo | break
    todo := rest
    for src in d.sources.getD i [] do
      unless needed.contains src do
        needed := needed.insert src
        todo := src :: todo
  return needed

/-- SSA copies name the same value. Materialize a copy in its allocated
    home only if a primitive, call, return, or another needed copy reads it.
    This includes address-taken inputs and destructive in/out operands. -/
def coalesce (p : CheckedProc) (code : Array Core.Instr) : Option (Array Core.Instr) := Id.run do
  unless code.any (fun i => i matches .step (.set _ (.reg _)) ..) do return none
  let needed := (code.foldl (Demand.collect p.decl) {}).live
  let mut body := code
  let mut changed := false
  for h : pc in [:code.size] do
    if let .step (.set d _) next _ := code[pc] then
      unless needed.contains d do
        body := body.set! pc (.jump next)
        changed := true
  unless changed do return none
  let targets := jumpTargets body
  for h : pc in [:code.size] do
    if let .step (.cmp ..) yes no := body[pc]! then
      let good := targets[yes]?.getD yes
      if good == targets[no]?.getD no then body := body.set! pc (.jump good)
  return some body

end Vive.Core.SSA
