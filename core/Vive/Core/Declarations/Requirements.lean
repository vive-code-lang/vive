-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Unique
import Vive.Core.Check.BankEffects
import Vive.Core.Declarations.Interface
import Vive.Core.Declarations.Names
import Vive.Core.DeferredIndex
import Vive.Core.Effects.Flow
import Vive.Core.ExclusiveSlices.Children
import Vive.Core.Instantiation.Reader
import Vive.Core.Instantiation.Selection
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.Uses
import Vive.Core.ScalarInputs.Rules
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Calls
import Vive.Core.IR.TypeTraversal
import Vive.Source.Reachable

/-! Project the duties of a public generic after substituting the types supplied
    by its forwarding calls. Concrete admission still selects the actual body. -/
namespace Vive.Core.Declarations

open Requirements (Use Table)

/-- Spellings that resolve to the given procedure in the requesting module. -/
structure LocalNames where
  origin : Option String
  names : Std.HashMap String String
  /-- Nominal identities published in the source files supplying method choices. -/
  publicTypes? : Option Source.Reachable.Paths := none

structure RequirementView where
  methods : Analysis.Associations String ProcedureBindings
  rows : Table
  procedures : Std.HashMap String Proc
  records : List Record
  caller : Option LocalNames
  frames : Std.HashMap String ExclusiveSlices.Prefix := {}

/-- Duties are indexed by checked worker slots. Keep their authored positions
    for presentation without changing the grants read by effect inference. -/
def RequirementView.childFrames (v : RequirementView) (workers : List CheckedProc)
    (names : Std.HashMap String String := {}) : RequirementView := Id.run do
  let mut frames := {}
  for q in workers do
    let name := names.getD q.decl.name q.decl.name
    let some d := v.procedures[name]? | continue
    if !(ExclusiveSlices.children d).isEmpty then
      frames := frames.insert name (ExclusiveSlices.Prefix.forWorker d q.decl.args.length)
  return {v with frames}

private def RequirementView.visibleType (v : RequirementView) (t : Ty) : Bool :=
  let published := (v.caller.bind (·.publicTypes?)).all fun names => (typeReferences [t]).all names.contains
  published && !t.anyTerm fun
    | .named n _ => (v.records.find? (·.name == n)).any (fun r => r.isPrivate && v.caller.bind (·.origin) != some r.origin)
    | _ => false

private def RequirementView.visible (v : RequirementView) (app : ProcInstance) : Bool :=
  let callable := match v.caller with
    | some local_ => local_.names.contains app.name
    | none => v.procedures[app.name]?.any (!·.isPrivate)
  callable && app.types.all v.visibleType

private def forward (site duty : Use) (bindings : List (String × Ty)) : Use :=
  {duty.subst bindings with location := site.location, origin := site.origin}

private noncomputable def remaining (v : RequirementView) (path : List String) :=
  v.procedures.keys.filter (!path.contains ·)

private theorem forward_lt (v : RequirementView) (fresh : ¬path.contains name)
    (hit : v.procedures[name]? = some impl) :
    (remaining v (name :: path)).length < (remaining v path).length := by
  have sub : remaining v (name :: path) = (remaining v path).filter (· != name) := by
    simp only [remaining,List.filter_filter,List.contains_cons,Bool.not_or,bne]
  rw [sub,List.length_filter_lt_length_iff_exists]
  refine ⟨name,?_,by simp⟩
  simpa [remaining,Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,
        Std.HashMap.contains_eq_isSome_getElem?,hit] using fresh

/-- Visit each receiver application once per public declaration. Seeing the same
    implementation again with different arguments can require further concrete
    specialization. Its public caller is the name the client can actually check. -/
private def RequirementView.expand (v : RequirementView) (root : ProcInstance)
    (path : List String) (u : Use) : StateM (Std.HashSet ProcInstance) (List Use) := do
  let deferred := fun app => [{u with selectedBodies := [app]}]
  if u.selectedBody.isSome then return [u]
  match u.goal with
  | .property kind ty =>
    if let some params := kind.parameters v.records ty then
      return params.map fun n => {u with goal := .property kind (.var n)}
    return [u]
  | .integerLimit .. | .bytePlain _ | .workerSafe _ | .isolated _ | .restricted .. | .sharedBank .. => return [u]
  | .disposeOnFault app ty =>
    return (Requirements.guardedResidents v.records ty).map fun t => {u with goal := .disposeOnFault app t}
  | .binding app =>
    if let some choices := v.methods.lookup app.name then
      match choices.choose app.types ProcedureBindings.fixedReceiver? with
      | .exact _ => return []
      | .forward inst =>
        if (← get).contains inst then return []
        if _fresh : path.contains inst.name then return deferred root
        else match _found : v.procedures[inst.name]? with
          | none => return deferred app
          | some impl =>
            modify (·.insert inst)
            let bindings := impl.params.zip inst.types
            let duties := (v.rows[inst.name]?.getD []).reverse
            return (← duties.mapM fun duty => v.expand root (inst.name :: path) (forward u duty bindings)).flatten
      | .missing => if (choices.receiverTarget? app.types).isSome then return deferred app
      | .original => pure ()
    return [u]
termination_by (remaining v path).length
decreasing_by exact forward_lt v _fresh _found

private def RequirementView.publish (v : RequirementView) (root : ProcInstance) (u : Use) : Use :=
  let accessible := match u.selectedBody with
    | some app => v.visible app
    | none => match u.goal with
      | .property _ ty | .integerLimit ty _ | .bytePlain ty => v.visibleType ty
      | .binding app | .workerSafe app | .isolated app | .restricted app _ | .sharedBank app _ => v.visible app
      | .disposeOnFault app ty => v.visible app && v.visibleType ty
  if !accessible then {u with selectedBodies := [root]} else
    ExclusiveSlices.frameUse (fun n => v.frames[n]?) u

private def permissionCall? (u : Use) : Option ProcInstance :=
  match u.selectedBody, u.goal with
  | none, .workerSafe a | none, .isolated a | none, .restricted a _ => some a
  | _, _ => none

/-- A disposer or an unconditional safety duty settles the corresponding
    conditional requirement. Apply the same rule to a selected method's role. -/
private def pending (uses : List Use) : List Use := Id.run do
  unless uses.any (fun u => u.goal matches .disposeOnFault ..) do return uses
  let drops := uses.filterMap fun u => match u.selectedBody, u.goal with
    | none, .property .dispose t => some t | _, _ => none
  let safe := Std.HashSet.ofList (uses.filterMap permissionCall?)
  return uses.filter fun u => match u.selectedBody, u.goal with
    | none, .disposeOnFault app t => !drops.contains t && !safe.contains app
    | _, _ => true

private def RequirementView.duties (v : RequirementView) (d : Proc) : List Use := Id.run do
  let uses := (v.rows[d.name]?.getD []).reverse
  -- The solver leaves only parameter obligations for these two predicates.
  if uses.all (fun u => u.selectedBodies.isEmpty && u.goal matches .property .. | .integerLimit ..) then return uses
  let root := ProcInstance.mk d.name (d.params.map Ty.var)
  let expanded := ((uses.mapM (v.expand root [])).run' {}).flatten
  let rows := (pending expanded).map (v.publish root)
  return (rows.foldl Use.insertReported []).reverse

def parameterBound (d : Proc) (uses : List Use) (kind : TypeBound) (n : String) :=
  d.bounds.contains (kind,n) || uses.any fun u =>
    u.selectedBody.isNone && u.goal == .property (Requirements.propertyOf kind) (.var n)

def RequirementView.forProcedure (v : RequirementView) (d : Proc) : List Use :=
  let uses := v.duties d
  let row := uses.filter fun u => match u.selectedBody, u.goal with
    | none, .property .order (.var n) => !parameterBound d uses .key n
    | _, _ => true
  match v.caller with
  | none => row
  | some local_ => row.map (·.rename fun n => local_.names[n]?.getD n)

private def serves (types : Source.Reachable.Paths) (b : ProcedureBindings) :=
  let receiver := fun (t : Ty) => match t with | .named n _ => types.contains n | _ => false
  b.targets.any (·.1.head?.any receiver) || b.receivers.any (receiver ·.1) || b.families.any (types.contains ·.1)

@[inline] private def editableScalar (kept : Nat → Bool) (copied : String → Bool) (i : Nat) (s : Slot) :=
  s.live && (s.ty.isScalar || s.ty matches .var _) && !kept i && !copied s.name

private abbrev unprotected (d : Proc) := editableScalar d.requiredReadOnly.contains d.valueInputs.contains

/-- A procedure's aggregate mask can omit inputs preserved only after
    substitution, including those forwarded to a polymorphic helper. -/
def uncoveredInput (d : Proc) (readOnly : List Nat) :=
  let width := d.args.length
  Analysis.withMembers width (readOnly ++ d.requiredReadOnly) fun kept =>
  Analysis.withMembers width d.valueInputs fun copied =>
    !Analysis.Indexed.all d.args fun i s => !editableScalar kept copied i s

private abbrev Scalars := Std.HashMap String (Proc × Thunk (ScalarInputs.Retained ProcInstance))

private def followScalar (bodies : Scalars) : BankEffects.Formal → Result (List BankEffects.Formal)
  | (a,i) => do
    let some (d,rows) := bodies[a.name]? | throw "unknown procedure"
    unless unprotected d i d.args[i]! do return []
    let some children := rows.get[i]?.join | throw "input may change"
    let bindings := d.params.zip a.types
    return children.map fun (child,j) => (child.subst bindings,j)

/-- An ordinary write prevents sharing a view's stack or repeating a
    scalar. At a method boundary the decision follows the selected input. -/
private def inputUse (v : RequirementView) (bank : Thunk BankEffects.Index) (scalar : Thunk Scalars)
    (source : String → String) (q : CheckedProc) : InputUse := Id.run do
  let inst := ProcInstance.mk q.decl.name (q.decl.params.map Ty.var)
  let position := fun n i => match v.frames[n]? with
    | some frame => if i < frame.physical then none else some (frame.ordinary i)
    | none => some i
  let method := fun (a : ProcInstance) => (v.methods.lookup (source a.name)).isSome
  let mut out : InputUse := {}
  for (s,i) in q.decl.args.zipIdx do
    let view := s.ty.isView
    unless view || unprotected q.decl i s do continue
    let some input := position (source inst.name) i | continue
    let next := if view then BankEffects.forwarding [] bank.get else followScalar scalar.get
    -- Start inside the body, even when this worker is itself a default.
    let reached := (next (inst,i)).bind fun roots =>
      Analysis.Reachable.reachableFromRoots roots fun k => if method k.1 then .ok [] else next k
    let .ok targets := reached |
      if view then out := {out with bankWrites := input :: out.bankWrites}
      else out := {out with scalarWrites := input :: out.scalarWrites}
      continue
    for (a,j) in targets do
      unless method a do continue
      let app := {a with name := source a.name}
      let some pos := position app.name j | continue
      let d := v.procedures[app.name]!
      unless view || unprotected d pos d.args[pos]! do continue
      let duty := if view then InputDuty.sharedBank input pos else .readOnly input pos
      out := {out with forwarded := out.forwarded.alter app fun xs => some (duty :: xs.getD [])}
  return {out with bankWrites := out.bankWrites.reverse, scalarWrites := out.scalarWrites.reverse}

structure MethodSelections where
  calls : String → List ProcInstance := fun _ => []
  permissions : String → Std.HashMap ProcInstance (List Use) := fun _ => {}
  effects : String → Option (Nat × List Effects.Event) := fun _ => none
  inputs : String → InputUse := fun _ => {}

/-- Intersect a granted input path with the resource actually passed to
    the method. Leave a check on the enclosing call if an origin is open. -/
private def permissionAt (records : List Record) (args : List Slot) (grants : List Effects.Permit)
    (inputs : List Slot) (values : Effects.State) : Option Effects.Policy := do
  let mut limits := []
  for (input,i) in inputs.zipIdx, v in values do
    unless input.live do continue
    guard (!v.isEmpty)
    -- Repacked fields can have distinct origins. Overlapping paths can
    -- grant a record but exclude one of its fields, which a Permit cannot express.
    let paths := v.mergeSort (fun a b => compare a.1 b.1 != .gt)
    guard (!(paths.zip paths.tail).any fun (x,y) => x.1.isPrefixOf y.1)
    for (dest,id) in paths do
      match id with
      | .input root fields =>
        let names := Effects.fieldNames records input.ty dest
        guard (names.length == dest.length)
        for grant in grants do
          if grant.slot != root then continue
          let part := {grant with fields := grant.fields.take fields.length}
          let (_,_,path) ← (Effects.resolve records args part).toOption
          if path.isPrefixOf fields then
            limits := {grant with slot := i, fields := names ++ grant.fields.drop fields.length} :: limits
      | .fresh _ | .literal _ => pure ()
      | .unknown => failure
  return .allows limits.reverse.eraseDups

private abbrev Grants := Std.HashMap ProcInstance (List Effects.Policy)

private def inputsAt (d : Proc) (types : List Ty) : List Slot :=
  let subst := d.params.zip types
  d.args.map fun s => {s with ty := s.ty.subst subst}

private def projected (ctx : Effects.Context) (source : String → String)
    (d : Proc) (types : List Ty) (calls : List (ProcInstance × Effects.State))
    (grants : List Effects.Permit) : Grants := Id.run do
  let bindings := d.params.zip types
  let args := inputsAt d types
  let mut out := {}
  for (app,values) in calls do
    let app := app.subst bindings
    let inputs := inputsAt ctx.procs[app.name]!.decl app.types
    let some policy := permissionAt ctx.program.records args grants inputs values | continue
    let key := {app with name := source app.name}
    out := out.alter key fun xs => some (policy :: xs.getD [])
  return out

/-- A file reader can compare paths without learning the field names of
    a private record used only between two hidden workers. -/
private def RequirementView.publicGrant (v : RequirementView) (app : ProcInstance)
    (policy : Effects.Policy) : Effects.Policy := Id.run do
  let policy := ExclusiveSlices.framePolicy v.frames[app.name]? policy
  let .allows limits := policy | return policy
  if v.caller.isNone || limits.all (·.fields.isEmpty) then return policy
  let args := inputsAt v.procedures[app.name]! app.types
  return .allows (limits.map fun limit =>
    if limit.fields.isEmpty || v.visibleType args[limit.slot]!.ty then limit else
    match Effects.resolve v.records args limit with
    | .ok (_,_,fields) => {limit with fields := fields.map fun i => "#" ++ toString i}
    | .error _ => limit)

private def permissions (v : RequirementView) (via : ProcInstance → List ProcInstance)
    (project : ProcInstance → List Effects.Permit → Grants) (name : String) :
    Std.HashMap ProcInstance (List Use) := Id.run do
  let mut out := {}
  for u in pending (v.rows.getD name []) do
    let target := match u.selectedBody, u.goal with
      | none, .disposeOnFault a _ | none, .sharedBank a _ => some a
      | _, _ => permissionCall? u
    let some call := target | continue
    let grants := deferredIndex fun _ => match u.goal with
      | .restricted _ (.allows limits) => project call limits
      | _ => {}
    for app in via call do
      let uses := match u.goal with
        | .restricted _ policy =>
          let limits := if call.name == app.name then [policy] else grants.get.getD app []
          if limits.isEmpty then [{u with goal := .workerSafe app}] else
            limits.map fun p => {u with goal := .restricted app (v.publicGrant app p)}
        | .sharedBank .. => [ExclusiveSlices.frameUse (fun n => v.frames[n]?) u]
        | _ => [u]
      out := out.alter app fun xs => some (uses ++ xs.getD [])
  return out

private def methodCalls (v : RequirementView) (sites : String → List (String × List Ty))
    (project : ProcInstance → List Effects.Permit → Grants) (base : MethodSelections) : MethodSelections :=
  let forward := fun (a : ProcInstance) => (v.procedures[a.name]?).elim [] fun d =>
    if (v.methods.lookup a.name).isSome then [] else ProcInstance.atSites (sites a.name) (d.params.zip a.types)
  -- Admission checked finite specialization. Visit swapped arguments on
  -- recursive calls, then reuse this symbolic result for each caller.
  let choices := v.procedures.map fun n d => Thunk.mk fun _ =>
    let app := ProcInstance.mk n (d.params.map Ty.var)
    let called := (app.reachableFrom fun a => .ok (forward a)).toOption.getD []
    called.filter fun a => (v.methods.lookup a.name).isSome
  let via := fun (a : ProcInstance) =>
    if (v.methods.lookup a.name).isSome then [a] else
    (choices[a.name]?).elim [] fun calls => calls.get.map (·.subst (v.procedures[a.name]!.params.zip a.types))
  {base with
    calls := fun name => (sites name).flatMap fun (n,ts) => via ⟨n,ts⟩
    permissions := permissions v via project}

/-- Follow checked calls up to the next method, including generated slice
    workers under their source names. Choices own their nested calls. -/
def RequirementView.checkedSelections (v : RequirementView) (p : Checked)
    (names : Std.HashMap String String := {}) : MethodSelections :=
  let source := fun n => names.getD n n
  let ctx := deferredIndex fun _ => Effects.Context.mk p p.proceduresByName {names := []}
  let index := Thunk.mk fun _ => if names.isEmpty then ctx.get.procs else
    Analysis.toMap p.procs fun q => (source q.decl.name,q)
  -- Reuse the symbolic frame when several callers restrict the same helper.
  let facts := deferredIndex fun _ => index.get.map fun _ q => Thunk.mk fun _ =>
    let inst := ProcInstance.mk q.decl.name (q.decl.params.map Ty.var)
    (Effects.body ctx.get inst).map fun (flow,inputs) => ((q.decl.args.length,flow.effects),inputs)
  let effects := fun (n : String) => (facts.get[n]?.bind (·.get)).map Prod.fst
  let banks := deferredIndex fun _ => BankEffects.index ctx.get.procs
  let scalars := deferredIndex fun _ =>
    let growing := deferredIndex fun _ => p.unreachableGrowth
    ctx.get.procs.map fun name q => (q.decl,Thunk.mk fun _ =>
      let uses := ScalarInputs.bodyUses q
      if q.decl.params.isEmpty || q.allReachable.toOption.getD false || growing.get.isEmpty then uses else
      -- A declaration-wide scalar proof can cover this edge without substitution.
      -- Otherwise the forwarding path has no finite typed certificate.
      let blocked := fun (child : ProcInstance × Nat) => growing.get.contains (name,child.1)
      uses.mapIdx fun i row => row.bind fun children => do
        unless children.any blocked do return children
        guard (ScalarInputs.preserves p q i)
        return children.filter (!blocked ·))
  let paths := deferredIndex fun _ => index.get.map fun _ q => Thunk.mk fun _ => inputUse v banks scalars source q
  let inputs := fun (n : String) =>
    if (v.procedures[n]?).any (fun d => !d.isMethod && (d.args.any (·.ty.isView) || uncoveredInput d [])) then
      (paths.get[n]?.map (·.get)).getD {} else {}
  if p.methods.isEmpty then {effects,inputs} else
  let bodies := index.get
  let v := if names.isEmpty then v else
    {v with procedures := bodies.fold (fun out n q => out.insertIfNew n q.decl) v.procedures}
  let sites := fun n =>
    let calls := (bodies[n]?.bind (·.callSites.toOption)).getD []
    if names.isEmpty then calls else calls.map fun (target,ts) => (source target,ts)
  let project := fun (a : ProcInstance) grants =>
    match facts.get[a.name]?.bind (·.get) with
    | none => {}
    | some (_,inputs) => projected ctx.get source bodies[a.name]!.decl a.types inputs grants
  methodCalls v sites project {effects,inputs}

/-- Keep the instantiated selection keys before public spelling or a private
    implementation reduces the obligation to a check of the enclosing call. -/
def RequirementView.applications (v : RequirementView) (name : String)
    (selections : MethodSelections := {}) : List ProcInstance :=
  let direct := selections.calls name
  let selected := Std.HashSet.ofList direct
  Analysis.unique <| direct ++ (v.rows.getD name []).flatMap fun u =>
    -- The default owns its guarded selections. Attributing them here
    -- would hide a new unconditional call to the same inner method.
    if u.selectedBody.any selected.contains then [] else
    let chosen := u.selectedBodies
    match u.goal with
    | .binding a | .workerSafe a | .isolated a | .restricted a _ | .sharedBank a _ | .disposeOnFault a _ =>
      a :: chosen
    | _ => chosen

/-- A public generic or a nominal receiver can bring implementations into
    scope without re-exporting the method. Follow the original duties since
    projection can discharge an exact binding. -/
def RequirementView.requiredBindings (v : RequirementView) (roots : List String)
    (types : Source.Reachable.Paths := {}) (selections : MethodSelections := {}) : List (Proc × ProcedureBindings) := Id.run do
  let selected := Std.HashSet.ofList roots
  let mut pending := roots
  unless types.isEmpty do
    for (name,d) in v.procedures do
      if !d.isPrivate && (v.methods.lookup name).any (serves types) then pending := name :: pending
  let reached := Analysis.Reachable.reachableFromRoots pending fun name =>
    let calls := (v.applications name selections).map (·.name)
    .ok ((v.methods.lookup name).elim calls (·.implementations ++ calls))
  return (reached.toOption.getD []).filterMap fun name => do
    guard (!selected.contains name)
    return (← v.procedures[name]?,← v.methods.lookup name)

end Vive.Core.Declarations
