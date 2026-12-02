-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import Vive.Std.Primitives
import Vive.Core.Methods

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

/-- A launched worker starts at its first instruction. Give a directly
    selected native leaf an ordinary frame in which the provider is called
    once and its two exits are forwarded unchanged. -/
private def providerWorker (name target : String) (callee : Proc) (caller : Proc) (line : Line) : Proc :=
  let emit := fun words => ({location := line.location,content := .text words} : Line)
  let call := emit (["call",target] ++ callee.args.map (·.name) ++ ["->","ok","err"])
  { name, location := line.location, origin := caller.origin, isPrivate := true,
    params := callee.params, args := callee.args, yes := callee.yes, no := callee.no, locals := [],
    labels := [("ok",1),("err",2)], body := #[
      {call with resolvedCall := some (callee.params.map Ty.var)},emit ["return","ok"], emit ["return","err"]] }

/-- A private forwarding declaration is shared within the lexical scope
    that can call the leaf. Ordinary calls retain their original targets. -/
def parallelProviders (p : Program) (headers : List Proc) : Result Program := do
  unless p.procs.any (·.nativeLeaf.isSome) || headers.any (·.nativeLeaf.isSome) do return p
  let joined := fun (d : Proc) => d.body.any (·.words.head? == some "parallel dispatch")
  unless p.procs.any joined do return p
  let scope ← (← ProcedureScope.bind p.procs).addImports headers
  let mut names : Std.HashMap (String × String) String := {}
  let mut workers := #[]
  let mut rewritten := #[]
  for d in p.procs do
    if !joined d then
      rewritten := rewritten.push d
      continue
    let mut body := d.body
    for pc in [:d.body.size] do
      let ["parallel dispatch","->",start,_] := d.body[pc]!.words | continue
      let some left := d.labels.lookup start | continue
      let no :: yes :: "->" :: _ := d.body[left]!.words.reverse | continue
      for n in [left] ++ [yes,no].filterMap d.labels.lookup do
        let line := d.body[n]!
        let "call" :: spelling :: rest := line.words | continue
        let target := spelling.takeWhile (· != '<')
        let some callee := (scope.resolve d.origin target).toOption | continue
        unless callee.nativeLeaf.isSome do continue
        let key := (d.origin,target)
        unless names.contains key do
          let mut privateName := s!"(joined {target})"
          while scope.names.contains privateName do privateName := privateName ++ "_"
          workers := workers.push (providerWorker privateName target callee d line)
          names := names.insert key privateName
        body := body.set! n {line with content := ["call",names[key]!] ++ rest}
    rewritten := rewritten.push {d with body}
  return {p with procs := (rewritten ++ workers).toList}

end Vive.Core.Check
