-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Encoding
import Vive.Analysis.Worklist
import Vive.Core.Parallel.Site
import Vive.Core.CallEffects.Sources
import Vive.Core.SourceScope

namespace Vive.Core.Capabilities

open Vive.Standard (Ctx Cut)

def usesSchedule (p : CheckedProc) := p.decl.capabilities.used || p.code.any fun
  | .step (.bank _) .. | .step (.protocol _) .. | .step .choice .. => true
  | _ => false

def checkCallable (graph : Checked) : Result Unit := do
  if graph.procs.any (fun q => q.decl.capabilities.used || q.code.any (fun ins => ins matches .step (.protocol _) ..)) then
    throw "a callable host entry cannot supply protocol grants or observe service state"

def require (given expected : Ctx) : Result Unit := do
  unless Standard.rules.fits given expected do throw "procedure frame does not supply the declared protocol state"

def split (cut : Cut) (state : Ctx) : Result (Ctx × Ctx) :=
  (Standard.rules.split cut state).elim (.error "cannot split the held protocol grants") .ok

def join (cut : Cut) (a b : Ctx) : Result Ctx :=
  (Standard.rules.join cut a b).elim (.error "cannot rejoin the returned protocol states") .ok

def callCut (caller : CheckedProc) (pc : Nat) (callee : Proc) : Cut :=
  (caller.decl.body[pc]!.grantCut.getD callee.capabilities.entry.callCut).model

def forkCut (caller : CheckedProc) (site : Parallel.Site) (left right : Proc) : Cut :=
  (caller.decl.body[site.gate]!.grantCut.getD (left.capabilities.entry.forkCut right.capabilities.entry)).model

def authorityOp : Standard.Op → Standard.Op
  | .inl (.sendWord block _) => .inl (.channel (.send block (.word 0)))
  | .inl (.recvWord block _) => .inl (.channel (.recv block .word))
  | op => op

abbrev Claim := Nat × Ctx
abbrev Table := Std.HashMap Nat Ctx

/-- The successors must receive exactly these grants. -/
def expand (program : Checked) (faulty : Std.HashSet String) (p : CheckedProc) (pc : Nat) (state : Ctx) (ins : Instr) :
    Result (List Claim) := do
  let target := fun name => (program.findProc? name).elim (.error s!"unknown procedure '{name}'") (fun q => pure q.decl)
  match ins with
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

/-- The first visit contributes the successors. Each later arrival
    checks the grant against the previously visited state. -/
@[inline] def visit (program : Checked) (faulty : Std.HashSet String) (q : CheckedProc) (item : Claim)
    (rest : List Claim) (seen : Table) : Result (List Claim × Table) := do
  let (pc,state) := item
  let edges ← q.decl.atInstruction pc do
    if let some prior := seen[pc]? then require state prior; return []
    expand program faulty q pc state q.code[pc]!
  return (edges ++ rest, seen.insert pc state)

def entry (q : CheckedProc) : List Claim := if q.code.isEmpty then [] else [(0,q.decl.capabilities.entry.model)]

/-- Check the grant held on every reachable edge of the resolved graph. Slot
    liveness and loans are checked on those same calls by the storage rules. -/
def states (program : Checked) (faulty : Std.HashSet String) (p : CheckedProc) : Result Table := do
  if p.decl.nativeLeaf.isSome && p.decl.capabilities.used then throw s!"foreign procedure '{p.decl.name}' cannot receive or return protocol grants"
  inline <| Analysis.Worklist.run (entry p) {} (visit program faulty p)

def check (p : Checked) : Result Unit := do
  unless p.procs.any usesSchedule do return
  let faulty := Std.HashSet.ofList (← p.faultingProcs)
  for q in p.procs do discard <| states p faulty q

end Vive.Core.Capabilities
