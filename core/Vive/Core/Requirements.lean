-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Graph
import Vive.Core.Requirements.Sites
import Vive.Core.Parallel

/-! Collect constraints from checked uses. Occupancy, borrow origins and call effects
    are inputs to inference. Native calling conventions are chosen after admission. -/
namespace Vive.Core.Requirements

def declared (d : Proc) : List Use :=
  (bounds d).map fun (kind,n) => ⟨.property kind (.var n), d.location, .direct "declared bound", none⟩

def checkInstances (p : Checked) (instances : List ProcInstance) : Result Unit := do
  let procs := p.proceduresByName
  for inst in instances do
    let d := (procs.get! inst.name).decl
    (checkArguments p.records d (d.params.zip inst.types)).mapError fun e =>
      s!"{d.location}: declared bound for '{inst.name}': {e}"

/-- Uses implicit in a declaration and in the cleanup plan, before CFG traversal. -/
def initialUses (ctx : Context) (q : CheckedProc) : List Use :=
  let forgets := q.implicitForgets.map fun (pc,ty) =>
    ⟨.property .forget ty, q.decl.body[pc]!.location, .direct "discarded value", none⟩
  let uses := declared q.decl ++ forgets
  match q.decl.callback with
  | some (name,types) =>
    if (ctx.program.methods.lookup name).any (!·.hasDefault) then
      ⟨.binding name types,q.decl.location,.call name,none⟩ :: uses
    else uses
  | none => uses

def callbackCalls (ctx : Context) (q : CheckedProc) : List (String × Call) :=
  match q.decl.callback with
  | none | some (_,[]) => []
  | some (name,types) =>
    [(name,⟨q.decl.name,q.decl.location,ctx.procs[name]!.decl.params.zip types⟩)]

def prepare (ctx : Context) (choose : Instr → Nat → Option Site)
    (q : CheckedProc) : Result Body := do
  let sites ← q.filterMapReachable choose
  let parallel ← ctx.workers.elim (pure []) fun _ => Parallel.requirements ctx.program q
  let uses := initialUses ctx q ++ parallel ++ sites.flatMap (Site.uses q ctx.program)
  let facts ← uses.mapM (reduce ctx q.decl.name)
  return ⟨facts.flatten,callbackCalls ctx q ++ sites.filterMap (Site.call q)⟩

private def hasWorkers (p : Checked) := p.procs.any fun q => Parallel.hasGate q || q.decl.foreignMode == .transport

private def workerRestrictions (p : Checked) (instances : List ProcInstance) (seeds : List Fact) : Result (Option CallRestrictions) :=
  if hasWorkers p || seeds.any (fun f => f.use.goal matches .workerSafe _) then some <$> p.callRestrictions instances true else pure none

def infer (p : Checked) (instances : List ProcInstance) (seeds : List Fact := []) : Result Table :=
  if p.records.any (fun r => r.isResource || r.isHostOwned) ||
      p.procs.any (fun q => !q.decl.params.isEmpty) || hasWorkers p then do
    let faults ← p.callRestrictions instances false
    let workers ← workerRestrictions p instances seeds
    let ctx : Context := ⟨p, faults, workers, p.proceduresByName⟩
    let nodes ← p.procs.mapM (prepare ctx (select ctx.procs faults))
    let graph := Graph.ofBodies nodes
    {graph with roots := seeds ++ graph.roots}.solve ctx
  else pure {}

end Vive.Core.Requirements
