-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Parallel.Site
import Vive.Values.CallEffects
import Vive.Values.SourceScope
import Vive.Source.Call

namespace Vive.Values.Capabilities

open Vive.Standard (Ctx Cut)

def usesSchedule (p : CheckedProc) := p.decl.capabilities.used || p.code.any fun
  | .step (.bank _) .. | .step (.protocol _) .. | .step .choice .. => true
  | _ => false

def checkCallable (graph : Checked) : Result Unit := do
  if graph.procs.any (fun q => q.decl.capabilities.used || q.code.any (fun ins => ins matches .step (.protocol _) ..)) then
    throw "a callable host entry cannot supply protocol grants or observe service state"

private def require (given expected : Ctx) : Result Unit := do
  unless Standard.rules.fits given expected do throw "procedure frame does not supply the declared protocol state"

private def split (cut : Cut) (state : Ctx) : Result (Ctx × Ctx) :=
  (Standard.rules.split cut state).elim (.error "cannot split the held protocol grants") .ok

private def join (cut : Cut) (a b : Ctx) : Result Ctx :=
  (Standard.rules.join cut a b).elim (.error "cannot rejoin the returned protocol states") .ok

def callCut (caller : CheckedProc) (pc : Nat) (callee : Proc) : Result Cut := do
  let grants := caller.decl.body[pc]!.grants
  let resolver := Vive.Std.Primitives.resolver caller.decl.imports
  if grants.isEmpty then return resolver.callCut callee.capabilities.entry
  resolver.cut [] grants

def forkCut (caller : CheckedProc) (site : Parallel.Site) (left right : Proc) : Result Cut := do
  let grants := caller.decl.body[site.gate]!.grants
  if !grants.isEmpty then return ← (Vive.Std.Primitives.resolver caller.decl.imports).cut [] grants
  let side := fun (l r : Bool) => if l && r then Frame.Cut.inner () else if l then .left else .right
  let l := left.capabilities.entry
  let r := right.capabilities.entry
  return ((0,l.1.2), side l.2.1.isSome r.2.1.isSome, side l.2.2.isSome r.2.2.isSome)

private def authorityOp : Standard.Op → Standard.Op
  | .inl (.sendWord block _) => .inl (.channel (.send block (.word 0)))
  | .inl (.recvWord block _) => .inl (.channel (.recv block .word))
  | op => op

/-- Check the grant held on every reachable edge of the resolved graph. Slot
    liveness and loans are checked on those same calls by the storage rules. -/
private partial def procedure (program : Checked) (faulty : List String) (p : CheckedProc) : Result Unit := do
  if p.decl.foreignSymbol.isSome && p.decl.capabilities.used then throw s!"foreign procedure '{p.decl.name}' cannot receive or return protocol grants"
  if p.code.isEmpty then return
  let mut work := [(0,p.decl.capabilities.entry)]
  let mut seen : Std.HashMap Nat Ctx := {}
  let target := fun name => (program.findProc? name).elim (.error s!"unknown procedure '{name}'") (fun q => pure q.decl)
  while !work.isEmpty do
    let (pc,state) :: rest := work | break
    work := rest
    let line := p.decl.body[pc]!
    let label := (p.decl.labels.find? (·.2 == pc)).map (·.1) |>.getD (toString pc)
    let location := s!"{line.location}: {p.decl.name}/{label}: {String.intercalate " " line.words}"
    let edges : List (Nat × Ctx) ← problemAt location do
      if let some prior := seen[pc]? then require state prior; return []
      match p.code[pc]! with
      | .ret ok =>
        unless Standard.rules.fits state (if ok then p.decl.capabilities.yes else p.decl.capabilities.no) do
          throw "held protocol grants do not match this exit"
        return []
      | .fault => require state ({} : Frontend.Capabilities).entry; return []
      | .jump dst => return [(dst,state)]
      | .step (.protocol op) yes no =>
        let some (a,b) := Standard.rules.prim (authorityOp op) state | throw "operation requires protocol permissions from a held grant in the declared state"
        return (a.map (yes, ·)).toList ++ (b.map (no, ·)).toList
      | .step (.call name _ _ windows) yes no =>
        let d ← target name
        let cut ← callCut p pc d
        let (passed,kept) ← split cut state
        require passed d.capabilities.entry
        if faulty.contains name then require kept ({} : Frontend.Capabilities).entry
        let a ← join cut d.capabilities.yes kept
        let b ← join cut d.capabilities.no kept
        return [(yes,a),(no,b)] ++ (if windows.isEmpty then [] else [(no,state)])
      | .step .joinStart _ _ =>
        let site ← Parallel.site p pc
        let l ← target site.left.name
        let r ← target site.right.name
        let cut ← forkCut p site l r
        let (a,b) ← split cut state
        require a l.capabilities.entry; require b r.capabilities.entry
        let exits ← ([true,false].flatMap fun x => [true,false].map (x, ·)).mapM fun (x,y) => do
          let joined ← join cut (if x then l.capabilities.yes else l.capabilities.no)
            (if y then r.capabilities.yes else r.capabilities.no)
          return (site.continuation x y, joined)
        return exits ++ (if p.decl.body[pc]!.totalFork then [] else [(site.unstarted,state)])
      | .step op yes no => return (yes,state) :: (if op.canTakeFailure then [(no,state)] else [])
    seen := seen.insert pc state
    work := edges ++ work

def check (p : Checked) : Result Unit := do
  unless p.procs.any usesSchedule do return
  let faulty ← p.faultingProcs
  p.procs.forM (procedure p faulty)

end Vive.Values.Capabilities
