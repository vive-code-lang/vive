-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import Vive.Core.Declarations.Interface
import Vive.Core.Declarations.Requirements
import Vive.Core.IR.CaseFields
import Vive.Core.IR.ExitMasks

/-! Caller-visible declarations of a checked Core program. -/
namespace Vive.Core.Declarations

/-- Restrictions reached without selecting another implementation. The
    name-based ABI also includes overrides that a concrete caller can skip. -/
def bodyRestrictions (workers : List CheckedProc) (methods : MethodTable) (records : List Record) :
    Result (CallPolicies (Std.HashSet String) × List (String × String)) := do
  let native := CallPolicy.Storage.index records workers methods
  let (direct,edges) ← CallPolicy.collect (CallPolicies.add native) workers ⟨[],[],[]⟩ []
  let choices := Std.HashSet.ofList (methods.map Prod.fst)
  let ordinary := edges.filter fun (_,callee) => !choices.contains callee
  let blocked := Dependents.members ordinary
  let faults := blocked direct.faults
  let workers := if direct.workers == direct.faults then faults else blocked direct.workers
  let isolation := if direct.isolation == direct.workers then workers else blocked direct.isolation
  return (⟨faults,workers,isolation⟩,ordinary)

def bodyExcludes (r : CallPolicies (Std.HashSet String)) (name : String) : List String :=
  [("faultFree",r.faults),("workerSafe",r.workers),("isolated",r.isolation)].filterMap fun (key,blocked) =>
    if blocked.contains name then some key else none

def checksResources (r : CallPolicies (Std.HashSet String)) (name : String) : Bool :=
  r.isolation.contains name && !r.workers.contains name

private def receiverBinding (params : List String) (procs : Std.HashMap String Proc) (entry : Ty × String) :
    Option ReceiverBinding := do
  let impl ← procs[entry.2]?
  let required := fun k =>
    (params.zip impl.params).filterMap fun (source, target) => if impl.bounds.contains (k,target) then some source else none
  return ⟨entry.1, required .key, required .order⟩

def procedure (name : String) (d : Proc) (view : RequirementView) (explain : Bool) : Procedure :=
  let binding := view.methods[d.name]?
  let requirements := view.forProcedure d
  let required := parameterBound d requirements
  let keys := d.params.filter (required .key)
  let orders := d.params.filter fun n => !keys.contains n && required .order n
  { name, params := d.params, keyParams := keys, orderParams := orders, requirements, explainRequirements := explain
    deadlockFree := d.deadlockFree
    spawn := d.spawn? == some true
    defaultOverrides := (binding.filter (·.hasDefault)).toList.flatMap (fun b => b.targets.reverse.map Prod.fst)
    floatParams := d.params.filter (required .floating)
    methodBindings? := if d.isMethod then binding.map fun b => b.targets.reverse.map (·.1) else none
    interfaceMember? := d.interfaceMember
    methodFamilies? := do
      let b ← binding
      guard (!b.families.isEmpty)
      return b.families.reverse.map fun (name,f) => Ty.named name (f.params.map Ty.var) :: f.associated
    methodReceiverBindings? := do
      let b ← binding
      guard (!b.receivers.isEmpty)
      return b.receivers.reverse.filterMap (receiverBinding d.params.tail view.procedures)
    formals :=
      let width := d.args.length
      d.withExitMasks width fun ok err =>
      Analysis.withMembers width d.valueInputs fun byValue =>
        d.args.map fun a =>
          let choices := a.origins.bind fun o => if o matches .alternatives .. then some o.roots else none
          ⟨a.name, a.ty, a.live, ok a.name, err a.name, a.exactRoot?, choices, a.productRoots?,
           if byValue a.name then some true else none⟩ }

/-- Specialize the permission once for a batch of field queries. -/
private def readPermission (r : Record) (origin : Option String) :
    {read : String → Bool // read = r.canReadFieldFrom origin} :=
  let all := r.canOpenFrom origin
  let width := if all || r.isHostOwned then 0 else r.fields.length
  ⟨Analysis.withMembers width r.readableFields fun listed name => all || (!r.isHostOwned && listed name),rfl⟩

def nominal (records : List Record) (origin : Option String) (r : Record) : Nominal :=
  let origin := origin.map fun file => r.layoutAuthority ⟨file,some file⟩
  let canOpen := r.canOpenFrom origin
  { name := r.name, params := r.params, resource := r.isResource, hostOwned := r.isHostOwned,
    anchor := r.anchor, anchorView? := r.anchor.map Ty.anchorView,
    anchorField? := if canOpen then r.anchorField else none,
    pairedRoots? := r.pairRoots? records (r.params.map Ty.var),
    pairedFields? := if canOpen then r.pairedFields else none,
    constructible := canOpen
    fields := if r.cases.isEmpty then
      let read := (readPermission r origin).val
      r.fields.filterMap fun f => if read f.name then some ⟨f.name,f.ty⟩ else none
      else []
    alternatives := if r.openCases || canOpen then
      (r.casesAt (r.params.map Ty.var)).map fun (name,fs) => (name,fs.map (·.1.ty))
      else []
    uses := r.derives.map ValueUse.spelling
    openMethods := r.vtable.map Prod.fst
    hostView := r.isHostView, reprC := r.reprC, alignment := r.alignment, allocator := r.allocator,
    disposer := r.disposer }

private def requirementView (methods : MethodTable) (rows : Requirements.Table)
    (procs : List Proc) (records : List Record) (caller : Option LocalNames) : RequirementView :=
  let byName := if methods.isEmpty && rows.isEmpty then {} else
    procs.foldl (fun index d => index.insert d.name d) ({} : Std.HashMap String Proc)
  ⟨Analysis.Associations.table methods, rows, byName, records, caller, {}⟩

/-- Check the whole program. An external client sees public declarations; a supplied
    origin sees that module's lexical scope. Both use original source spellings. -/
def ofProgram (p : Program) (callerOrigin : Option String := none)
    (labels? : Option (String → List String) := none) : Result Interface :=
  withRequirements p fun scope methods checked workers rows =>
    let entries := (p.procs.zip scope.procs).filterMap fun (source, authored) => do
      let visible ← match callerOrigin with
        | none => scope.publics[source.name]?
        | some origin => (scope.resolveCall ⟨origin,some origin⟩ source.name).toOption
      guard (visible.name == authored.name)
      return (source.name, authored)
    let entries := labels?.elim entries fun labels =>
      entries.flatMap fun (key,d) => (labels key).map (·,d)
    let caller := if callerOrigin.isNone && labels?.isNone then none else
      let names := entries.foldl (fun names (name,d) => names.insertIfNew d.name name) ({} : Std.HashMap String String)
      some {origin := callerOrigin, names : LocalNames}
    let view := requirementView methods rows scope.procs p.records caller
    let view := if workers.isEmpty then view else view.childFrames checked.procs workers
    let procedures := entries.map fun (name,d) => procedure name d view (callerOrigin == some d.origin)
    -- Checking topologically orders records for layout. Preserve declaration order,
    -- including forward references, from the now-checked program.
    ⟨procedures, p.records.map (nominal p.records callerOrigin), []⟩

/-- Project the already admitted package vocabulary for Surface provider bindings. -/
def ofChecked (p : Checked) (rows : Requirements.Table) : Interface := Id.run do
  let procs := p.procs.map (·.decl)
  let view := requirementView p.methods rows procs p.records none
  return ⟨(procs.filter (!·.isPrivate)).map (fun d => procedure d.name d view false),
          p.records.map (nominal p.records none), []⟩

end Vive.Core.Declarations
