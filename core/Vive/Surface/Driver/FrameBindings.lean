-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver.FrameRequest
open Lean
open Core.Declarations (RequirementView)

private def ordered : List Json → Json
  | [] => .arr #[]
  | [j] => .arr #[j]
  | rows =>
    let keys := Std.TreeMap.ofList <| rows.map fun j => (j.compress,j)
    .arr (keys.toList.map Prod.snd).toArray

private def obligations (label : String → String) (uses : List Core.Requirements.Use)
    (hidden? : Option String := none) : Json :=
  ordered <| uses.map fun u =>
    let row := Core.Declarations.asJson integerJson (Core.Declarations.requirementAs label false u)
    -- A private implementation's deferred check belongs to this choice.
    if u.selectedBody.any (fun a => hidden? == some a.name) then row.setObjVal! "procedure" .null else row

def apiRequirements (types : Frame.TypeNames) (view : RequirementView) (p : Core.Proc) :
    Json × List Core.Ty :=
  let uses := view.forProcedure p
  (obligations (fun n => types.bindings.getD n n) uses,uses.flatMap Core.Declarations.requirementTypes)

private def named (key : String) (name : Option String) :=
  name.toList.map fun n => (key,toJson n)

private structure Selection where
  fields : List (String × Json)
  types : List Core.Ty
  uses? : Option (List Core.Requirements.Use) := none
  hidden? : Option String := none

private def Selection.references (s : Selection) :=
  Core.Declarations.typeReferences (s.types ++ (s.uses?.getD []).flatMap Core.Declarations.requirementTypes)

private def Selection.describe (label : String → String) (s : Selection) :=
  let tuple := s.types.map fun t => Core.Declarations.asJson integerJson (Core.Declarations.typeJsonAs label t)
  let rules := s.uses?.toList.map fun us => ("requires",obligations label us s.hidden?)
  json (("types",toJson tuple) :: s.fields ++ rules)

private structure Policy where
  name? : Option String
  applications : List Selection
  choices : List Selection

private def Policy.describe (label : String → String) (p : Policy) :=
  let describe := Selection.describe label
  json <| named "name" p.name? ++ [
    ("applications",ordered (p.applications.map describe)),("choices",ordered (p.choices.map describe))]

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
      | none => if sole then "" else (row.describe masked).compress
    for s in row.applications ++ row.choices do
      let context := Thunk.mk fun _ => (s.describe masked).compress
      for (key,pos) in s.references.zipIdx do
        if reached.contains key then continue
        if visible.contains key then extra := extra.insert key
        else roles := roles.alter key fun xs => some ((owner.get,context.get,pos) :: xs.getD [])
  let keys := sorted (roles.toList.map fun (id,uses) => (sorted uses,id))
  return (Std.HashMap.ofList (keys.zipIdx.map fun ((_,id),j) => (id,ordinal j)),extra.toList)

/-- Follow the checked edges through generated slice wrappers under the authored names. -/
private def Input.defaultSelections (i : Input) (view : RequirementView) (roots : List String) :
    Core.Declarations.DefaultSelections := Id.run do
  unless i.sourceMethods.any (·.2.hasDefault) do return {}
  let source := fun n => i.workerNames.getD n n
  let bodies := Analysis.toMap i.checked.procs fun p => (source p.decl.name,p)
  let view := if i.workerNames.isEmpty then view else
    {view with procedures := bodies.fold (fun out n p => out.insertIfNew n p.decl) view.procedures}
  return view.defaultSelections roots i.sourceMethods fun n =>
    let calls := (bodies[n]?.bind (·.callSites.toOption)).getD []
    if i.workerNames.isEmpty then calls else calls.map fun (target,ts) => (source target,ts)

/-- A selected entry or receiver can bring a policy into scope without
    publishing the worker. Its applications include forwarded substitutions. -/
def apiBindings (i : Input) (types : Frame.TypeNames) (whole : Bool) (ds : Array Source.Declaration)
    (reached : Source.Reachable.Paths) : List (String × Json) × List String := Id.run do
  let (symbols,view) := i.requirements.get
  let some ⟨_,names,some publicTypes⟩ := view.caller | return ([],[])
  let entries := ds.toList.map fun d =>
    let key := Source.Targets.name d.procedure.get!.name
    (symbols.getD key key,key)
  let visible := i.files.exports.getD i.root.file.get! {}
  let inherent := if !whole then [] else visible.inherent.toList.flatMap fun (k,members) =>
    members.toList.map fun (member,id) => (id,types.bindings.getD k k ++ "." ++ member)
  let roots := (Std.HashSet.ofList ((entries ++ inherent).map Prod.fst)).toList
  let direct := roots.filterMap fun n => do
    return (← view.procedures[n]?,← view.methods.lookup n)
  let defaults := i.defaultSelections view roots
  let policies := direct ++ view.requiredBindings roots reached defaults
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
    for a in view.applications n defaults do
      if (view.methods.lookup a.name).isNone then continue
      let a := if names.contains n then a else a.subst (p.params.zip (params p))
      let site : Selection := {fields := named "caller" names[n]?,types := a.types}
      calls := calls.alter a.name fun xs => some (site :: xs.getD [])
  let choice := fun (kind target : String) (ts : List Core.Ty) =>
    let p := view.procedures[target]!
    let hidden? := if names.contains target then none else some target
    let uses := view.forProcedure p
    let uses := if hidden?.isNone then uses else
      let subst := p.params.zip (params p)
      uses.map (·.subst subst)
    Selection.mk [("kind",toJson kind)] ts (some uses) hidden?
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
  let describe := Policy.describe fun n => hidden.getD n (label n)
  return ([("bindings",ordered (rows.map describe))],more)

end Vive.Surface.Driver.FrameRequest
