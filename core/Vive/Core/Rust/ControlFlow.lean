-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.LoopEntry
import Vive.Core.IR.Declarations

/-! Lay out Rust blocks and retain the symbols referenced by reachable code. -/
namespace Vive.Core.Rust

inductive Reference where
  | worker (name : String)
  | table (symbol : String)
  deriving BEq

structure Block where
  code : String
  targets : List Nat
  uses : List Reference := []

structure Source where
  code : String
  uses : List Reference

private def liveUses (blocks : List Block) (live : Array Bool) : List Reference :=
  blocks.zipIdx.flatMap fun (b,i) => if live[i]! then b.uses else []

abbrev Edge := Nat → Nat → String
abbrev Blocks := Edge → Result (List Block)

namespace ControlFlow

/-- Leave a forward label or continue the loop at a backward target. -/
private def edge (pc target : Nat) := if target <= pc then s!"continue 'loop{target};" else s!"break 'b{target};"

private partial def region (code : Array String) (loops : Array Nat) (live : Array Bool)
    (start stop : Nat) (inside : Option Nat := none) : String := Id.run do
  let mut out := ""; let mut pc := start
  while pc < stop do
    unless live[pc]! do
      pc := pc+1
      continue
    let stopLoop := loops[pc]!
    let (body,next) := if stopLoop > pc && inside != some pc then
      (s!"'loop{pc}: loop " ++ "{\n" ++ region code loops live pc stopLoop (some pc) ++ "\n}",stopLoop)
      else (code[pc]!,pc+1)
    out := s!"'b{pc}: " ++ "{\n" ++ out ++ "\n}\n" ++ body
    pc := next
  return out
/-- Emit a checked procedure with single-entry, nested loop intervals. -/
private def emit (successors : List (List Nat)) (code : List String)
    (live : Array Bool := Array.replicate code.length true) : Except String String := do
  let loops := Vive.ControlFlow.loopEnds successors.toArray live
  for (endA,a) in loops.toList.zipIdx do
    if endA > a then
      for (endB,b) in loops.toList.zipIdx do
        if a < b && b < endA && endA < endB then throw "host loops require noncrossing source-layout intervals"
      for (targets,pc) in successors.zipIdx do
        unless live[pc]! do continue
        for target in targets do
          if a < target && target < endA && (pc < a || endA <= pc) then throw "entry into loop body"
  return region code.toArray loops live 0 code.length

private def reachable (successors : List (List Nat)) : Except String (Array Bool) :=
  let edges := successors.toArray
  (Vive.ControlFlow.reachable edges.size (fun pc => edges[pc]!)).mapError
    fun pc => s!"invalid Rust branch target {pc}"

/-- Retry the same blocks in graph order when source order makes forward
    branches look like loops. All branch labels use the same checked layout. -/
private def emitReordered (successors : Array (List Nat))
    (render : (Nat → Nat → String) → Except String (Array String)) : Except String (Option String) := do
  let some layout := Vive.ControlFlow.reversePostorder? successors | return none
  let code ← render fun pc dst => edge (layout.position pc) (layout.position dst)
  let order := layout.order.toList
  let targets := order.map fun old => successors[old]!.map layout.position
  return (emit targets (order.map fun old => code[old]!)).toOption

/-- Split a side entry only after both ordinary layouts failed. Render each
    instruction with its original effects and an edge into the chosen layout. -/
private def emitSplit (edges : Array (List Nat)) (live : Array Bool)
    (render : (Nat → Nat → String) → Except String (Array String)) : Except String (Option String) := do
  let some plan := Vive.ControlFlow.LoopEntry.find? edges live | return none
  let graph := plan.graph edges
  let kept ← reachable graph.toList
  let originals ← render fun pc dst =>
    let atPC := plan.original pc
    edge atPC (plan.target atPC dst)
  let copies ← render fun pc dst => edge (pc-1) (plan.target (pc-1) dst)
  let code := (List.range graph.size).map fun pc =>
    let old := plan.source pc
    if plan.copied pc then copies[old]! else originals[old]!
  return (emit graph.toList code kept).toOption


private def structured (render : Blocks) : Result (Option Source) := do
  let blocks ← render edge
  let targets := blocks.map (·.targets)
  let live ← reachable targets
  return (emit targets (blocks.map (·.code)) live).toOption.map fun text => ⟨text,liveUses blocks live⟩

/-- Prefer nested labels in source order. A scalar retry can remove side entries
    introduced by read fusion. Reorder or split the remaining graph before dispatch. -/
def render (preferred : Blocks) (scalar : Option Blocks) : Result Source := do
  if let some body ← structured preferred then return body
  if let some plain := scalar then
    if let some body ← structured plain then return body
  let blocks ← preferred fun _ dst => s!"pc = {dst}; continue;"
  let targets := blocks.map (·.targets)
  let live ← reachable targets
  let uses := liveUses blocks live
  let code := fun labels => do return ((← preferred labels).map (·.code)).toArray
  if let some text ← emitReordered targets.toArray code then return ⟨text,uses⟩
  if let some text ← emitSplit targets.toArray live code then return ⟨text,uses⟩
  let arms := blocks.zipIdx.filterMap fun (b,i) =>
    if live[i]! then some (s!"{i} => " ++ "{ " ++ b.code ++ " }") else none
  return ⟨"let mut pc: usize = 0;\nloop { match pc {\n" ++ String.intercalate ",\n" arms ++
    ",\n_ => unreachable!(),\n} }",uses⟩

end ControlFlow

end Vive.Core.Rust
