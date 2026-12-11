-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees

/-! Match selected diagnostics to reachable calls in the authored worker. -/
namespace Vive.Core

def Instr.atCall? (bindings : List (String × Ty)) (pick : ProcInstance → Nat → Option α)
    (ins : Instr) (pc : Nat) : Option α :=
  match ins with
  | .step (.call name types _ _) .. => pick (ProcInstance.ofCall name types bindings) pc
  | _ => none

/-- A callback declared by a foreign driver has no instruction PC. -/
def CheckedProc.firstCall? (q : CheckedProc) (types : List Ty) (pick : ProcInstance → Nat → Option α) : Option α :=
  (q.firstReachable? (Instr.atCall? (q.decl.params.zip types) pick)).toOption.join

def CheckedProc.callLocation (q : CheckedProc) (pc : Option Nat) : String :=
  let row := pc.bind (q.decl.body[·]?)
  (row.map (·.location)).getD q.decl.location

/-- On refusal, visit calls in the same PC order as `callSites`. Successful
    instantiations need only the cached requests. -/
def Checked.methodError (p : Checked) (q : CheckedProc) (types : List Ty) (why : String) : String :=
  let caller := ProcInstance.mk q.decl.sourceName types
  let site := q.firstCall? types fun request pc =>
    if (p.selectMethod request).isOk then none else some (request,pc)
  let location := q.callLocation (site.map Prod.snd)
  let missing : Option ProcInstance := do
    let (request,_) ← site
    guard (!(p.methods.select request).isOk)
    let target ← p.findProc? request.name
    return {request with name := target.decl.sourceName}
  let detail := missing.elim why ProcInstance.unbound
  -- Split and range adapters call the worker of the same source method.
  if missing == some caller then s!"{location}: {detail}"
  else s!"{location}: {detail} in '{caller.spelling}'"

end Vive.Core
