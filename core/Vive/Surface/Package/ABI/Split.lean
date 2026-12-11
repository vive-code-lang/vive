-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.ABI.Plan

/-! Both exits can name the same logical output. Retain the whole
    physical group so that later references reuse its exact positions. -/
namespace Vive.Surface.Package.Plan

open Vive.Compiler.Package (WordContract)

/-- A result projection identifies actual formal positions. Mutually
    exclusive payloads can share lanes and need not be contiguous. -/
structure Lane where
  name : String
  index : Nat
  deriving Inhabited

structure Output where
  type : Ty
  lanes : Array Lane

def Output.names (o : Output) := o.lanes.map Lane.name

def Output.place (o : Output) (r : WordContract) : WordContract :=
  let atLane := fun (i : Nat) => o.lanes[i]!.index
  {r with slot := atLane r.slot, guards := r.guards.map fun (i,tag) => (atLane i,tag)}

structure Home where
  owner : String
  type : Ty
  position : Lane

structure Both where
  result : ResultSlots
  assigned : Std.HashMap String Output := {}
  homes : Std.HashMap String Home := {}

def allocate (r : ResultSlots) (preferred carrier : String) : ResultSlots × Lane :=
  let index := r.slots.formals.size
  let (slots,name) := r.slots.add ⟨preferred,some carrier,false,.place,none⟩
  ({r with slots,outputs := r.outputs.push name},⟨name,index⟩)

/-- A previous exit's home is available when its nominal type agrees
    and its owner is absent from the current exit. -/
def reusable (plan : Both) (current : Std.HashMap String Ty) (name : String) (ty : Ty) : Option Lane :=
  (plan.homes[name]?).bind fun prior =>
    if prior.type == ty && !current.contains prior.owner then some prior.position else none

def outputLane (current : Std.HashMap String Ty) (owner carrier : String) (ty : Ty)
    (acc : Both × Array Lane) (i : Nat) : Both × Array Lane :=
  let (plan,lanes) := acc
  let name := Allocation.lane owner i
  let free := reusable plan current name ty
  let ⟨result,assigned,homes⟩ := plan
  let (result,pos) := match free with
    | some pos => (result,pos)
    | none => allocate result name carrier
  let homes := homes.insert name ⟨owner,ty,pos⟩
  (⟨result,assigned,homes⟩,lanes.push pos)

def reserveOutput (env : TypeEnv) (current : Std.HashMap String Ty) (plan : Both) (name : String) (ty : Ty) :
    Both × Output :=
  let carrier := Layout.carrier env ty
  let (next,lanes) := Analysis.Indexed.foldlRange (Layout.carrierCount env ty) (plan,#[])
    (outputLane current name carrier ty)
  let output := Output.mk ty lanes
  ({next with assigned := next.assigned.insert name output},output)

def slot (env : TypeEnv) (site : String) (types : Std.HashMap String Ty)
    (acc : Both × Array String) (p : Token) : Result (Both × Array String) := do
  let (plan,live) := acc
  let some t := types[p.text]? | throw s!"{site}: undeclared exit output {p.text}"
  if let some output := plan.assigned[p.text]? then
    if output.type != t then throw s!"{site}: {p.text} has different types on the two exits"
    return (plan, live ++ output.names)
  let (next,output) := reserveOutput env types plan p.text t
  return (next, live ++ output.names)

def types (site : String) (args : Array (Token × Layout.Field)) : Result (Std.HashMap String Ty) := do
  let mut fields : Std.HashMap String Ty := {}
  for (n,field) in args do
    if let some old := fields[n.text]? then
      unless old == field.type do throw s!"{site}: exit output {n.text} has conflicting payload types"
    fields := fields.insert n.text field.type
  return fields

def payload (env : TypeEnv) (site edge : String) (assigned : Std.HashMap String Output)
    (args : Array (Token × Layout.Field)) : Result (Array String × Array WordContract) := do
  let mut names := #[]
  let mut contracts := #[]
  for (p,field) in args do
    let some group := assigned[p.text]? | throw s!"{site}: missing output {p.text}"
    names := names ++ group.names
    contracts := contracts ++ (ranges env field.type 0 edge).map group.place
  return (names, contracts)

def branch (env : TypeEnv) (site : String) (exits : Array ExitDecl) (arms : Array Layout.Arm)
    (start : Both) (edge : String) : Result Both := do
  let some e := exits.find? (·.edge.text == edge) | throw s!"{site}: missing {edge} exit"
  let some a := arms.find? (·.tag == e.tag.text) | throw s!"{site}: missing constructor {e.tag.text}"
  if e.payload.size != a.fields.size then throw s!"{site}: {a.tag} needs {a.fields.size} payloads, got {e.payload.size}"
  let args := e.payload.zip a.fields
  let fields ← types site args
  let (plan,labels) ← e.live.foldlM (slot env site fields) (start,#[])
  let (names,contracts) ← payload env site edge plan.assigned args
  let r := plan.result
  return {plan with result := {r with
    yes := if edge == "ok" then labels else r.yes
    no := if edge == "err" then labels else r.no
    contracts := r.contracts ++ contracts
    projections := r.projections.push ⟨edge == "ok",a.ordinal,names⟩}}

def split (env : TypeEnv) (ty : Ty) (site : String) (exits : Array ExitDecl) (slots : Allocation.Slots) : Result ResultSlots := do
  let arms := Layout.arms env ty
  if arms.size != 2 || exits.size != 2 || exits[0]!.tag.text == exits[1]!.tag.text then
    throw s!"{site}: split exits must cover each of the two constructors exactly once"
  let yes ← branch env site exits arms {result := {slots}} "ok"
  return (← branch env site exits arms yes "err").result

end Vive.Surface.Package.Plan
