-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Primitives
import Vive.Core.Methods
import Vive.Source.Call

namespace Vive.Core.Check

/-- Add a comparison and a checked call for each arm. Authored PCs keep their
    labels, and every added block carries the dispatch site's source location. -/
def dispatch (scope : ProcedureScope) (p : Proc) : Result Proc := do
  let mut code := p.body
  let mut labels := p.labels
  for h : pc in [:p.body.size] do
    let line := p.body[pc]
    let op :: tag :: "in" :: rest := line.words | continue
    if op != "dispatch" && op != "taildispatch" then continue
    let (arms,tail) ← if op == "dispatch" then Vive.Source.splitClause "with" rest else
      pure (rest.takeWhile (· != "->"),rest.dropWhile (· != "->"))
    let (args,edges) ← Vive.Source.splitClause "->" tail
    let (ok,no,bad) ← match op,edges with
      | "dispatch",[yes,no] => pure (yes,no,no)
      | "dispatch",[yes,no,bad] => pure (yes,no,bad)
      | "taildispatch",[bad] => pure (s!"dispatch {pc} ok",s!"dispatch {pc} err",bad)
      | _,_ => throw s!"{line.location}: invalid dispatch continuations"
    let first :: _ := arms | throw s!"{line.location}: dispatch needs at least one target"
    let original ← scope.resolve p.origin first
    let name := fun (n : Nat) => s!"dispatch {pc} test {n}"
    code := code.set! pc {line with content := ["jump",name 0]}
    for (target,i) in arms.zipIdx do
      let callee ← scope.resolve p.origin target
      unless Methods.sameFrame original [] callee do throw s!"{line.location}: dispatch targets must have the same input and output slot types"
      let arm := s!"dispatch {pc} arm {i}"
      let next := if i+1 == arms.length then bad else name (i+1)
      labels := labels ++ [(name i,code.size),(arm,code.size+1)]
      code := code.push {line with content := ["eq",tag,toString i,"->",arm,next]}
      code := code.push {line with content := ["call",target] ++ args ++ ["->",ok,no], grantCut := ← Vive.Std.Primitives.grantCut? p.imports (Vive.Source.Call.parse args).grants, tailCall := op == "taildispatch"}
    if op == "taildispatch" then
      labels := labels ++ [(ok,code.size),(no,code.size+1)]
      code := code ++ #[{line with content := ["return","ok"]},{line with content := ["return","err"]}]
  return {p with body := code,labels}

end Vive.Core.Check
