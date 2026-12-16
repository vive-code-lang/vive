-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderFacts
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver.FrameRequest
open Lean
open Core.Declarations (RequirementView)
open Compiler.Package.Promises (unique)

private def obligations (label : String → String) (uses : List Core.Requirements.Use)
    (hidden? : Option String := none) : Json :=
  unique <| uses.map fun u =>
    let row := Core.Declarations.asJson integerJson (Core.Declarations.requirementAs label false u)
    -- A private implementation's deferred check belongs to this choice.
    if u.selectedBody.any (fun a => hidden? == some a.name) then row.setObjVal! "procedure" .null else row

def apiRequirements (types : Frame.TypeNames) (view : RequirementView) (p : Core.Proc) :
    Json × List Core.Ty :=
  let uses := view.forProcedure p
  (obligations (fun n => types.bindings.getD n n) uses,uses.flatMap Core.Declarations.requirementTypes)

/-- Project the permissions of an implementation under its authored name.
    Each additional method selection has a separate choice row. -/
def Input.bodyFields (i : Input) (calls : Core.Declarations.MethodSelections) :
    Except String (String → List (String × Json)) := do
  let c := i.checked
  let (policies,ordinary) ← Core.Declarations.bodyRestrictions c.procs c.methods c.records
  let drops := Core.DropEffects.index c.records
  let independent := Core.Dependents.members ordinary <| c.procs.filterMap fun q =>
    if Core.CallEnvironment.independentControls (Core.CallEnvironment.workerFlags drops q) then some q.decl.name else none
  let workers := Std.HashMap.ofList (i.workerNames.toList.map Prod.swap)
  return fun n =>
    let worker := workers.getD n n
    let blocked := Core.Declarations.bodyExcludes policies worker ++ if independent.contains worker then ["ambient"] else []
    let inputs := calls.inputs n
    let writes := inputs.writes ++
      Compiler.bodyReads inputs.ownerReads (calls.withoutDestinations n) (calls.conditionalReads n)
    if blocked.isEmpty then writes else
    let effects := if Core.Declarations.checksResources policies worker then calls.effects n else none
    writes ++ ("bodyExcludes",toJson blocked) :: effects.toList.map fun es =>
      ("bodyEffects",unique (Compiler.bodyEffects i.requirements.get.2.procedures[n]! es))

private def named (key : String) (name : Option String) :=
  name.toList.map fun n => (key,toJson n)

private structure Selection where
  worker : String
  public? : Option String
  types : List Core.Ty
  kind? : Option String := none
  uses : List Core.Requirements.Use := []
  inputs : List Core.Declarations.InputDuty := []
  requested : Core.Declarations.ApplicationReview := {}
  position : Nat := 0
  body : List (String × Json) := []

private def Selection.references (s : Selection) :=
  let more := if s.kind?.isSome then s.uses.flatMap Core.Declarations.requirementTypes else []
  Core.Declarations.typeReferences (s.types ++ more)

private def Selection.describe (label : String → String) (workers : Source.Symbols) (s : Selection) :=
  let tuple := s.types.map fun t => Core.Declarations.asJson integerJson (Core.Declarations.typeJsonAs label t)
  let worker := workers[s.worker]?
  let fields := match s.kind? with
    | none =>
      let caller := named "caller" (s.public? <|> worker)
      let duties := Core.Declarations.applicationRequirements integerJson s.requested s.uses s.inputs
      if duties.isEmpty then caller else
        ("requires",unique duties) :: caller
    | some kind =>
      let hidden := if s.public?.isSome then none else some s.worker
      ("kind",toJson kind) :: ("requires",obligations label s.uses hidden) :: named "worker" worker
  json (("types",toJson tuple) :: s.body ++ fields)

private structure Policy where
  name? : Option String
  applications : List Selection
  choices : List Selection

private def Policy.describe (label : String → String) (workers : Source.Symbols) (p : Policy) :=
  let describe := Selection.describe label workers
  json <| named "name" p.name? ++ [
    ("applications",unique (p.applications.map describe)),("choices",unique (p.choices.map describe))]

private def ordinal (i : Nat) := "#" ++ toString (i+1)

private def sorted [Ord α] (xs : List α) :=
  xs.mergeSort (fun a b => compare a b != .gt)

/-- Keep already exposed types and collect additional public declarations.
    Number private identities by their uses, without publishing their names. -/
private def bindingTypes (visible reached : Source.Reachable.Paths) (label : String → String)
    (rows : List Policy) : Source.Symbols × List String := Id.run do
  let masked := fun n => if visible.contains n || reached.contains n then label n else ""
  let mut extra : Source.Reachable.Paths := {}
  let mut roles : Std.HashMap String (List (String × String × Nat)) := {}
  let sole := (rows.countP (·.name?.isNone)) == 1
  for row in rows do
    let owner := Thunk.mk fun _ => match row.name? with
      | some name => name
      | none => if sole then "" else (row.describe masked {}).compress
    for s in row.applications ++ row.choices do
      let context := Thunk.mk fun _ => (s.describe masked {}).compress
      for (key,pos) in s.references.zipIdx do
        if reached.contains key then continue
        if visible.contains key then extra := extra.insert key
        else roles := roles.alter key fun xs => some ((owner.get,context.get,pos) :: xs.getD [])
  let keys := sorted (roles.toList.map fun (id,uses) => (sorted uses,id))
  return (Std.HashMap.ofList (keys.zipIdx.map fun ((_,id),j) => (id,ordinal j)),extra.toList)

private abbrev Selectors := Option String × List (Option String × List String)

/-- Number private workers from public entries. Sort by selection, using
    call order to distinguish otherwise identical policies along a cycle. -/
private def workerLabels (label : String → String) (rows : List Policy) : Source.Symbols := Id.run do
  let used := Std.HashSet.ofList (rows.flatMap fun row => row.applications.map (·.worker))
  let mut names : Source.Symbols := {}
  let key := fun (s : Selection) => (s.kind?,s.types.map (Core.Ty.spell {nominal := label}))
  let mut roots : List ((String × Selectors × Nat) × List String) := []
  let mut edges : Std.HashMap String (List ((Selectors × Nat) × List String)) := {}
  let mut rest := []
  for row in rows do
    let mut hidden := []
    for s in row.choices do
      if used.contains s.worker then
        match s.public? with
        | some n => names := names.insert s.worker n
        | none => hidden := s :: hidden
    if hidden.isEmpty then continue
    let targets := (sorted (hidden.map fun s => (key s,s.worker))).map Prod.snd
    let owner := (row.name?,sorted (row.choices.map key))
    rest := (owner,targets) :: rest
    if let some n := row.name? then roots := ((n,owner,0),targets) :: roots
    for s in row.applications do
      let edge := (owner,s.position+1)
      match s.public? with
      | some n => roots := ((n,edge),targets) :: roots
      | none => edges := edges.alter s.worker fun xs => some ((edge,targets) :: xs.getD [])
  if rest.isEmpty then return names
  -- A published receiver may bring a policy into scope without a call.
  let seeds := (sorted roots).flatMap Prod.snd ++ (sorted rest).flatMap Prod.snd
  let order := Analysis.Reachable.reachableFromRoots seeds fun n =>
    .ok ((sorted (edges.getD n [])).flatMap Prod.snd)
  return names.insertMany <| (order.toOption.getD []).zipIdx.map fun (n,j) => (n,ordinal j)

/-- A selected entry or receiver can bring a policy into scope without
    publishing the worker. Its applications include forwarded substitutions. -/
def apiBindings (i : Input) (types : Frame.TypeNames) (whole : Bool) (ds : Array Source.Declaration)
    (selections : Core.Declarations.MethodSelections) (body : String → List (String × Json))
    (reached : Source.Reachable.Paths) : List (String × Json) × List String := Id.run do
  let (symbols,view) := i.requirements.get
  let some ⟨_,names,some publicTypes⟩ := view.caller | return ([],[])
  let entries := ds.toList.map fun d =>
    let key := Source.Targets.name d.procedure.get!.name
    (symbols.getD key key,key)
  let visible := i.files.exports.getD i.root.file.get! {}
  let inherent := if !whole then [] else visible.inherent.toList.flatMap fun (k,members) =>
    members.toList.map fun (member,id) => (id,types.bindings.getD k k ++ "." ++ member)
  let roots := (entries ++ inherent).map Prod.fst
  let policies := view.requiredBindings roots reached selections
  if policies.isEmpty then return ([],[])
  let names := if whole then Analysis.Associations.extend names inherent else names.insertMany entries
  let view := {view with caller := some ⟨none,names,some publicTypes⟩}
  let params := fun (p : Core.Proc) =>
    if names.contains p.name then p.params.map Core.Ty.var
    else (List.range p.params.length).map (fun j => Core.Ty.var (ordinal j))
  let workers := roots ++ policies.flatMap fun (d,b) => d.name :: b.implementations
  let mut calls : Std.HashMap String (List Selection) := {}
  for n in Std.HashSet.ofList workers do
    let some p := view.procedures[n]? | continue
    let checks := Core.deferredIndex fun _ => (selections.permissions n,(selections.inputs n).forwarded,selections.review n)
    let hidden := if names.contains n then [] else p.params.zip (params p)
    for (a,j) in (view.applications n selections).zipIdx do
      if !view.methods.contains a.name then continue
      let (duties,forwarded,review) := checks.get
      let requested := review a
      let body := requested.fields none
      let inputs := forwarded.getD a []
      let uses := duties.getD a []
      let uses := if hidden.isEmpty then uses else uses.map (·.subst hidden)
      let a := if hidden.isEmpty then a else a.subst hidden
      let site : Selection := {worker := n, public? := names[n]?, types := a.types, uses, inputs, requested, body, position := j}
      calls := calls.alter a.name fun xs => some (site :: xs.getD [])
  let choice := fun (kind target : String) (ts : List Core.Ty) =>
    let p := view.procedures[target]!
    let public? := names[target]?
    let uses := view.forProcedure p
    let uses := if public?.isSome then uses else
      let subst := p.params.zip (params p)
      uses.map (·.subst subst)
    ({worker := target,public?,types := ts,kind? := some kind,uses,body := body target} : Selection)
  let mut rows := []
  for (d,b) in policies do
    let exact := b.targets.map fun (ts,n) => choice "exact" n ts
    let receivers := b.receivers.map fun (t,n) => choice "receiver" n (t :: params view.procedures[n]!)
    let families := b.families.map fun (key,f) =>
      let args := params view.procedures[f.target]!
      choice "family" f.target (.named key args :: f.types args)
    let defaults := if b.hasDefault then [choice "default" d.name (params d)] else []
    let choices := exact ++ receivers ++ families ++ defaults
    let uses := calls.getD d.name []
    rows := Policy.mk names[d.name]? uses choices :: rows
  let label := fun n => types.bindings.getD n n
  let (hidden,more) := bindingTypes publicTypes reached label rows
  let label := fun n => hidden.getD n (label n)
  let describe := Policy.describe label (workerLabels label rows)
  return ([("bindings",unique (rows.map describe))],more)

end Vive.Surface.Driver.FrameRequest
