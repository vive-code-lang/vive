import Vive.ControlFlow.LoopEntry

namespace Vive.RustControl

/-- Leave a forward label or continue the loop at a backward target. -/
def edge (pc target : Nat) := if target <= pc then s!"continue 'loop{target};" else s!"break 'b{target};"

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
def emit (successors : List (List Nat)) (code : List String)
    (live : Array Bool := Array.replicate code.length true) : Except String String := do
  let loops := ControlFlow.loopEnds successors.toArray live
  for (endA,a) in loops.toList.zipIdx do
    if endA > a then
      for (endB,b) in loops.toList.zipIdx do
        if a < b && b < endA && endA < endB then throw "host loops require noncrossing source-layout intervals"
      for (targets,pc) in successors.zipIdx do
        unless live[pc]! do continue
        for target in targets do
          if a < target && target < endA && (pc < a || endA <= pc) then throw "entry into loop body"
  return region code.toArray loops live 0 code.length

def reachable (successors : List (List Nat)) : Except String (Array Bool) :=
  let edges := successors.toArray
  (ControlFlow.reachable edges.size (fun pc => edges[pc]!)).mapError
    fun pc => s!"invalid Rust branch target {pc}"

/-- Retry the same blocks in graph order when source order makes forward
    branches look like loops. All branch labels use the same checked layout. -/
def emitReordered (successors : Array (List Nat))
    (render : (Nat → Nat → String) → Except String (Array String)) : Except String (Option String) := do
  let some layout := ControlFlow.reversePostorder? successors | return none
  let code ← render fun pc dst => edge (layout.position pc) (layout.position dst)
  let order := layout.order.toList
  let targets := order.map fun old => successors[old]!.map layout.position
  return (emit targets (order.map fun old => code[old]!)).toOption

/-- Split a side entry only after both ordinary layouts failed. Render each
    instruction with its original effects and an edge into the chosen layout. -/
def emitSplit (edges : Array (List Nat)) (live : Array Bool)
    (render : (Nat → Nat → String) → Except String (Array String)) : Except String (Option String) := do
  let some plan := ControlFlow.LoopEntry.find? edges live | return none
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

end Vive.RustControl
