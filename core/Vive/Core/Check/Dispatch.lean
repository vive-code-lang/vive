-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Fresh
import Vive.Source.Dispatch
import Vive.Source.Targets
import Vive.Std.Primitives
import Vive.Core.Methods.Diagnostic
import Vive.Core.SourceScope

namespace Vive.Core.Check

namespace Dispatch

/-- Every generated instruction belongs to its parent's source site. -/
structure Block (site : String) where
  label : String
  line : Line
  located : line.location = site

/-- The invalid-index branch keeps the entered frame in the caller. -/
def labels (pc : Nat) : Vive.Source.Dispatch.Transfer → String × String × String
  | .call _ yes no bad => (yes,no,bad.getD no)
  | .tail bad => (s!"dispatch {pc} ok",s!"dispatch {pc} err",bad)

/-- Read the targets and continuations of a dispatch. Targets are
    resolved at their own sites and must share one frame. -/
def expand (scope : ProcedureScope) (p : Proc) (pc : Nat) (line : Line) :
    Result (Array (Block line.location)) := do
  let some request ← Vive.Source.Dispatch.parse? line.words | return #[]
  let original ← scope.resolveAt p.layoutSite line.issuedIn request.first
  let arms := request.targets
  let count := arms.length
  let (ok,no,bad) := labels pc request.transfer
  let binding := request.transfer.binding
  let cut := Vive.Std.Primitives.grantCut? p.imports binding.grants
  let name := fun (n : Nat) => s!"dispatch {pc} test {n}"
  let mut blocks := #[]
  for (target,i) in arms.zipIdx do
    let row := line.forTarget i
    let callee ← scope.resolveAt p.layoutSite row.issuedIn target
    unless Methods.sameFrame original [] callee do throw ("dispatch target " ++ Methods.frameMismatch original [] callee)
    let arm := s!"dispatch {pc} arm {i}"
    let next := if i+1 == count then bad else name (i+1)
    let test := {line with content := ["eq",request.tag,toString i,"->",arm,next]}
    let call := {row with content := .invoke ⟨target,binding,.branch ok no⟩, grantCut := ← cut, tailCall := request.transfer.isTail}
    blocks := (blocks.push ⟨name i,test,rfl⟩).push ⟨arm,call,rfl⟩
  if request.transfer.isTail then
    blocks := blocks.push ⟨ok,{line with content := ["return","ok"]},rfl⟩
    blocks := blocks.push ⟨no,{line with content := ["return","err"]},rfl⟩
  return blocks

/-- Keep the entry PC and append the new blocks with their labels. -/
def install (body : Proc) (pc : Nat) (site : Line) (blocks : Array (Block site.location)) : Proc :=
  match blocks[0]? with
  | none => body
  | some first =>
    let jump := {site with content := ["jump",first.label]}
    {body with
      labels := body.labels ++ blocks.toList.mapIdx (fun i b => (b.label,body.body.size + i))
      body := body.body.set! pc jump ++ blocks.map (·.line)}

end Dispatch

/-- Expand each dispatch in source order, attaching its original site
    to any diagnostic from checking its targets or capabilities. -/
def dispatch (scope : ProcedureScope) (p : Proc) : Result Proc := do
  let mut body := p
  for h : pc in [:p.body.size] do
    let site := p.body[pc]
    let blocks ← atSource site.location (Dispatch.expand scope p pc site)
    body := Dispatch.install body pc site blocks
  return body

/-- A launched worker starts at its first instruction. Give a directly
    selected native leaf an ordinary frame in which the provider is called
    once and its two exits are forwarded unchanged. -/
def providerWorker (name target : String) (callee : Proc) (caller : Proc) (line : Line) : Proc :=
  let emit := fun words => ({location := line.location,content := .text words} : Line)
  let binding : Vive.Source.Call := ⟨some (callee.args.map (·.name)),[]⟩
  let call := Vive.Source.Instruction.invoke ⟨target,binding,.branch "ok" "err"⟩
  { name, location := line.location, origin := caller.origin, issuedIn := caller.issuedIn, isPrivate := true,
    params := callee.params, args := callee.args, yes := callee.yes, no := callee.no, locals := [],
    requiredReadOnly := callee.requiredReadOnly,
    labels := [("ok",1),("err",2)], body := #[
      {location := line.location,issuers := line.issuers,content := call,resolvedCall := some (callee.params.map Ty.var)},emit ["return","ok"], emit ["return","err"]] }

/-- Only the adapter's inner call needs the grant. The launch names
    a fresh worker local to the original caller. -/
def retargetWorker (name : String) (line : Line) :=
  {line with issuers := #[], content := Id.run (Vive.Source.Targets.mapInstruction line.content (fun _ => pure name))}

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
        let "call" :: spelling :: _ := line.words | continue
        let target := spelling.takeWhile (· != '<')
        let .ok callee := scope.resolveAt d.layoutSite line.issuedIn target | continue
        unless callee.nativeLeaf.isSome do continue
        let key := (d.origin,callee.name)
        unless names.contains key do
          let privateName := Identifier.fresh scope.names '_' s!"(joined {callee.name})"
          workers := workers.push (providerWorker privateName target callee d line)
          names := names.insert key privateName
        body := body.set! n (retargetWorker names[key]! line)
    rewritten := rewritten.push {d with body}
  return {p with procs := (rewritten ++ workers).toList}

end Vive.Core.Check
