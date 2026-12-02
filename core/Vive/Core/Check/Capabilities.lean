-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Encoding
import Vive.Core.Parallel.Site
import Vive.Core.CallEffects
import Vive.Core.SourceScope

namespace Vive.Core.Capabilities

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

def callCut (caller : CheckedProc) (pc : Nat) (callee : Proc) : Cut :=
  (caller.decl.body[pc]!.grantCut.getD callee.capabilities.entry.callCut).model

def forkCut (caller : CheckedProc) (site : Parallel.Site) (left right : Proc) : Cut :=
  (caller.decl.body[site.gate]!.grantCut.getD (left.capabilities.entry.forkCut right.capabilities.entry)).model

private def authorityOp : Standard.Op → Standard.Op
  | .inl (.sendWord block _) => .inl (.channel (.send block (.word 0)))
  | .inl (.recvWord block _) => .inl (.channel (.recv block .word))
  | op => op

/-- Check the grant held on every reachable edge of the resolved graph. Slot
    liveness and loans are checked on those same calls by the storage rules. -/
partial def states (program : Checked) (faulty : List String) (p : CheckedProc) : Result (Std.HashMap Nat Ctx) := do
  if p.decl.nativeLeaf.isSome && p.decl.capabilities.used then throw s!"foreign procedure '{p.decl.name}' cannot receive or return protocol grants"
  if p.code.isEmpty then return {}
  let mut work := [(0,p.decl.capabilities.entry.model)]
  let mut seen : Std.HashMap Nat Ctx := {}
  let target := fun name => (program.findProc? name).elim (.error s!"unknown procedure '{name}'") (fun q => pure q.decl)
  while !work.isEmpty do
    let (pc,state) :: rest := work | break
    work := rest
    let edges : List (Nat × Ctx) ← p.decl.atInstruction pc do
      if let some prior := seen[pc]? then require state prior; return []
      match p.code[pc]! with
      | .ret ok =>
        unless Standard.rules.fits state (if ok then p.decl.capabilities.yes else p.decl.capabilities.no).model do
          throw "held protocol grants do not match this exit"
        return []
      | .fault => require state ({} : IR.Grants).model; return []
      | .jump dst => return [(dst,state)]
      | .step (.protocol op) yes no =>
        let some (a,b) := Standard.rules.prim (authorityOp op.model) state | throw "operation requires protocol permissions from a held grant in the declared state"
        return (a.map (yes, ·)).toList ++ (b.map (no, ·)).toList
      | .step (.call name _ _ windows) yes no =>
        let d ← target name
        let cut := callCut p pc d
        let (passed,kept) ← split cut state
        require passed d.capabilities.entry.model
        if faulty.contains name then require kept ({} : IR.Grants).model
        let a ← join cut d.capabilities.yes.model kept
        let b ← join cut d.capabilities.no.model kept
        return [(yes,a),(no,b)] ++ (if windows.isEmpty then [] else [(no,state)])
      | .step .joinStart _ _ =>
        let site ← Parallel.site p pc
        let l ← target site.left.name
        let r ← target site.right.name
        let cut := forkCut p site l r
        let (a,b) ← split cut state
        require a l.capabilities.entry.model; require b r.capabilities.entry.model
        let exits ← ([true,false].flatMap fun x => [true,false].map (x, ·)).mapM fun (x,y) => do
          let joined ← join cut (if x then l.capabilities.yes else l.capabilities.no).model
            (if y then r.capabilities.yes else r.capabilities.no).model
          return (site.continuation x y, joined)
        return exits ++ (if p.decl.body[pc]!.totalFork then [] else [(site.unstarted,state)])
      | .step op yes no => return (yes,state) :: (if op.canTakeFailure then [(no,state)] else [])
    seen := seen.insert pc state
    work := edges ++ work
  return seen

def check (p : Checked) : Result Unit := do
  unless p.procs.any usesSchedule do return
  let faulty ← p.faultingProcs
  for q in p.procs do discard <| states p faulty q

end Vive.Core.Capabilities
