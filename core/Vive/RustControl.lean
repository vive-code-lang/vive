namespace Vive.RustControl

/-- Leave a forward label or continue the loop at a backward target. -/
def edge (pc target : Nat) := if target <= pc then s!"continue 'loop{target};" else s!"break 'b{target};"

private partial def region (code : Array String) (loops : Array Nat) (start stop : Nat) (inside : Option Nat := none) : String := Id.run do
  let mut out := ""; let mut pc := start
  while pc < stop do
    let stopLoop := loops[pc]!
    let (body,next) := if stopLoop > pc && inside != some pc then
      (s!"'loop{pc}: loop " ++ "{\n" ++ region code loops pc stopLoop (some pc) ++ "\n}",stopLoop)
      else (code[pc]!,pc+1)
    out := s!"'b{pc}: " ++ "{\n" ++ out ++ "\n}\n" ++ body
    pc := next
  return out
/-- Emit a checked procedure with single-entry, nested loop intervals. -/
def emit (successors : List (List Nat)) (code : List String) : Except String String := do
  let mut loops := Array.replicate code.length 0
  for (targets,pc) in successors.zipIdx do
    for target in targets do
      if target <= pc then loops := loops.set! target (max loops[target]! (pc+1))
  for (endA,a) in loops.toList.zipIdx do
    if endA > a then
      for (endB,b) in loops.toList.zipIdx do
        if a < b && b < endA && endA < endB then throw "host loops require noncrossing source-layout intervals"
      for (targets,pc) in successors.zipIdx do
        for target in targets do
          if a < target && target < endA && (pc < a || endA <= pc) then throw "entry into loop body"
  return region code.toArray loops 0 code.length

end Vive.RustControl
