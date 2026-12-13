-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Permissions
import Vive.Core.Requirements.Graph
import Vive.Core.Requirements.Sites
import Vive.Core.Parallel
import Vive.Core.Foreign.Parameters
import Vive.Core.Foreign.Recovery
import Vive.Source.LayoutQuery

/-! Collect constraints from checked uses. Occupancy, borrow origins and call effects
    are inputs to inference. Native calling conventions are chosen after admission. -/
namespace Vive.Core.Requirements

def declared (d : Proc) : List Use :=
  (bounds d).map fun (kind,n) => ⟨.property kind (.var n), d.location, .direct "declared bound", none⟩

/-- A layout query becomes a word in the graph. Its lexical type
    still constrains the substitution, even without an input of that type. -/
private def layoutUses (d : Proc) : List Use :=
  if d.params.isEmpty then [] else Array.toList <| d.body.filterMap fun row => do
    let some [t] := row.resolvedCall | none
    let .text (op :: _) := row.content | none
    let query ← Source.LayoutQuery.fromOp? op
    let goal ← match query with
      | .plain => some (.property .cObject t)
      | .signed => some (.property .integer t)
      | .fractionBits | .exponentBits | .bias => some (.property .floating t)
      | .width | .bitMask | .msbMask =>
        let .var name := t | none
        if d.bounds.contains (.floating,name) then none else some (.integerLimit t .width)
      | _ => none
    return ⟨goal, row.location, .direct op, none⟩

def checkInstances (p : Checked) (instances : List ProcInstance) : Result Unit := do
  let procs := p.proceduresByName
  for inst in instances do
    let d := (procs.get! inst.name).decl
    let bindings := d.params.zip inst.types
    (checkArguments p.records d bindings).mapError fun e =>
      s!"{d.location}: declared bound for '{inst.name}': {e}"
    for use in layoutUses d do
      let result := match use.goal with
        | .property k ty => k.check p.records (ty.subst bindings)
        | .integerLimit ty limit => limit.check (ty.subst bindings)
        | _ => pure ()
      result.mapError fun e => s!"{use.location}: {use.origin.describe}: {e}"

/-- Uses implicit in a declaration and in the cleanup plan, before CFG traversal. -/
def initialUses (ctx : Context) (q : CheckedProc) : List Use :=
  let forgets := q.implicitForgets.map fun (pc,ty) =>
    ⟨.property .forget ty, q.decl.body[pc]!.location, .direct "discarded value", none⟩
  let callback := q.decl.callback.bind fun (name,types) =>
    bindingUse? ctx.method? q.decl.location name types
  callback.toList ++ (declared q.decl ++ forgets)

private def residentUses (d : Proc) (ty : Ty) : List Use :=
  [.mobile,.dispose].map fun k => ⟨.property k ty, d.location, .direct "initialize", none⟩

/-- Ordinary callbacks cross a C boundary. A scoped edit instead invokes
    the selected worker on an initialized, mobile value that must survive. -/
private def callbackUses (ctx : Context) (d : Proc) : Result (List Use) := do
  let some (name,types) := d.callback | return []
  let target := ctx.procs[name]!.decl
  let subst := target.params.zip types
  if let some (.region .construct) := d.nativeLeaf then
    return residentUses d (target.args[1]!.ty.subst subst)
  if d.isRegion then
    let unwind := ctx.isConcrete d.name && ctx.faults.callEffect name types != .safe
    let mut edits := #[]
    for (src,dst) in d.args.zip target.args do
      let ty := dst.ty.subst subst
      if src.ty != ty then
        if unwind then
          discard <| (Foreign.emptyWrites ctx.program.records ty).mapError fun why => s!"{d.location}: {why}"
        edits := edits.push (Use.mk (.property .mobile ty) d.location (.direct "region edit") none)
    return edits.toList
  let formal := (target.args.drop 1).map fun s => {s with ty := s.ty.subst subst}
  return (d.args.drop 1 ++ formal).filterMap fun s => do
    guard (!Foreign.sharedInterface ctx.program.records s.ty)
    let ty ← (Foreign.methodParam (s.ty,s.methodMode)).objectType?
    return ⟨.property .cObject ty,d.location,.direct "C callback",none⟩

private def objectQueries (d : Proc) : List Use :=
  if let some (.region .initialize) := d.nativeLeaf then
    residentUses d d.args[1]!.ty
  else layoutUses d

/-- Typed views and C products constrain only the parameters that become
    actual fields. Explicit call tuples can introduce a product even if the
    caller has no place of that type. -/
def objectUses (ctx : Context) (q : CheckedProc) (sites : List Site) : Result (List Use) := do
  let views := q.decl.slots.filterMap fun s => match s.ty with
    | .view _ elem => some (Use.mk (.property .cObject elem) (s.location.getD q.decl.location) (.direct "typed view") none)
    | _ => none
  let use := fun why t => Use.mk (.property .cObject t) q.decl.location (.direct why) none
  let callbacks ← callbackUses ctx q.decl
  let needs := views ++ (callbacks ++ objectQueries q.decl)
  let some instances := ctx.objects? | return needs
  let slots := q.decl.slots.map (·.ty)
  let actuals := sites.flatMap fun s => (s.bindings.getD []).map Prod.snd
  let products ← instances (slots ++ actuals)
  return needs ++ products.map (use "repr C")

def callbackCalls (ctx : Context) (q : CheckedProc) : List (String × Call) :=
  match q.decl.callback with
  | none | some (_,[]) => []
  | some (name,types) =>
    [(name,⟨q.decl.name,q.decl.location,ctx.procs[name]!.decl.params.zip types⟩)]

def prepare (ctx : Context) (choose : Instr → Nat → Option Site)
    (q : CheckedProc) : Result Body := do
  let sites ← q.filterMapReachable choose
  let parallel ← ctx.workers.elim (pure []) fun _ => Parallel.requirements ctx.program q
  let objects ← objectUses ctx q sites
  let direct := sites.flatMap fun site => site.uses q ctx.program ctx.method?
  let uses := initialUses ctx q ++ parallel ++ direct ++ objects
  let facts ← uses.mapM (reduce ctx q.decl.name)
  return ⟨facts.flatten,callbackCalls ctx q ++ sites.filterMap (Site.call q)⟩

def hasWorkers (p : Checked) := p.procs.any fun q => Parallel.hasGate q || q.decl.foreignMode == .transport || q.decl.deadlockFree ||
  q.decl.body.any (fun line => line.isolatedCall || line.effectLimit.isSome)

def needsWorkers (p : Checked) (seeds : List Fact) : Bool :=
  hasWorkers p || seeds.any (fun f => f.use.goal matches .workerSafe _ | .isolated _ | .restricted ..)

def Context.forInference (p : Checked) (instances : List ProcInstance) (seeds : List Fact) : Result Context :=
  if needsWorkers p seeds then
    p.withCallPolicies instances fun faults workers isolation =>
      .ok { Context.ofProgram p faults (some workers) with isolation }
  else do
    let faults ← p.callRestrictions instances .noFault
    return Context.ofProgram p faults none

-- Intrinsic destinations require settlement even in a monomorphic program
-- with no declared resources. Generic nominal arguments can own them too.
mutual
def ownsDestination : Ty → Bool
  | .destinations _ | .destination _ => true
  | .array _ t | .arrayPrefix _ t | .cell t | .buf t | .slots t | .compact t => ownsDestination t
  | .named _ ts => argumentsOwnDestination ts
  | _ => false

private def argumentsOwnDestination : List Ty → Bool
  | [] => false
  | t :: ts => ownsDestination t || argumentsOwnDestination ts
end

theorem ownsDestination_named (n : String) (xs : List Ty) :
    ownsDestination (.named n xs) = xs.any ownsDestination := by
  rw [ownsDestination]
  induction xs <;> simp [argumentsOwnDestination, *]

def hasDestinations (p : Checked) :=
  p.records.any (fun r => r.fields.any (fun f => ownsDestination f.ty)) ||
    p.procs.any (fun q => q.decl.args.any (fun s => ownsDestination s.ty) ||
      q.decl.locals.any (fun s => ownsDestination s.ty))

/-- Programs with structural or conditional obligations run their inference graph. -/
@[inline] def needsInference (p : Checked) :=
  p.records.any (fun r => r.isResource || r.isHostOwned) ||
    p.procs.any (fun q => !q.decl.params.isEmpty) || hasWorkers p || hasDestinations p

def infer (p : Checked) (instances : List ProcInstance) (seeds : List Fact := []) : Result Table :=
  if needsInference p then do
    let ctx ← Context.forInference p instances seeds
    let nodes ← p.procs.mapM (prepare ctx (select ctx.procs ctx.faults))
    (Graph.seeded nodes seeds).solve ctx
  else pure {}

end Vive.Core.Requirements
