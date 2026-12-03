-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Manifest
import Vive.Compiler.Package.Reference

namespace ViveProofs.Scheduling.Manifest
open Vive.Core Reference

open Vive.Compiler.Opt (ProbeABI ProbeArgument)
open ViveProofs.Expressions.Packages (Meaning Text)
open Vive.Compiler.Package (referenceProgram invokeReference runReference)

/-- The public text codec needs the names and kinds of live
    slots, and the names and representations of fresh results. -/
structure Codec where
  inputs : List (String × Ty)
  outputs : Array (String × IntRep)
  deriving DecidableEq

private def parameter (s : Slot) := (s.name,s.ty)
private def slot (x : String × Ty) : Slot := {name := x.1,ty := x.2}

def Codec.ofHeader (d : Proc) : Result Codec := do
  let outputs ← d.hostSuccessResults
  unless outputs.all (fun (s,_) => s.ty.intDomain?.isSome && d.isFreshSuccessResult s) do
    throw "use an external oracle for this result ABI"
  return ⟨(d.args.filter (·.live)).map parameter,outputs.toArray.map fun (s,_) => (s.name,s.ty.intDomain?.get!.rep)⟩

def Codec.bind (abi : Codec) (name : String) (values : List String) : Result ProbeABI := do
  unless abi.inputs.length == values.length do throw s!"{name} expects {abi.inputs.length} inputs"
  let args ← (abi.inputs.zip values).zipIdx.mapM fun ((s,text),i) => ProbeArgument.prepare (slot s) text i
  return ⟨args,abi.outputs⟩

private theorem arguments (slots : List Slot) (values : List String) (i : Nat) :
    (((slots.map parameter).zip values).zipIdx i).mapM (fun ((s,text),k) => ProbeArgument.prepare (slot s) text k) =
      ((slots.zip values).zipIdx i).mapM (fun ((s,text),k) => ProbeArgument.prepare s text k) := by
  have one (s : Slot) (v : String) (k : Nat) : ProbeArgument.prepare (slot (parameter s)) v k = ProbeArgument.prepare s v k := rfl
  induction slots generalizing values i with
  | nil => rfl
  | cons s slots ih =>
    cases values with
    | nil => rfl
    | cons v values => simp only [List.map_cons,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,one,ih]

theorem Codec.prepare (hit : p.entry name = .ok q) :
    ProbeABI.prepare p {root := name,inputs := xs} = (ofHeader q.decl >>= fun form => form.bind name xs) := by
  simp only [ProbeABI.prepare,hit,ofHeader,Codec.bind,Bind.bind,Except.bind,pure,Except.pure]
  cases q.decl.hostSuccessResults
  · rfl
  · dsimp only
    split
    · simp only [List.length_map,arguments]
    · rfl

/-- Read the header declared in the source interface. Its
    success and refusal exits determine which fields the public
    command can represent and how it parses each argument. -/
def codec (m : Meaning) (name : String) : Result Codec := do
  let some s := m.bodies[name]? | throw s!"missing source procedure '{name}'"
  let some layout := s.layouts[s.fn.decl.name.text]? | throw s!"missing source interface '{name}'"
  let header ← Vive.Frontend.Header.read parseTy [] s.fn.path s.fn.path name layout.isPrivate layout.frame
  Codec.ofHeader header

def parse (t : Text) (name : String) (args : List String) : Result ProbeABI := do
  let fmt ← codec (← t.read) name
  fmt.bind name args

structure PackageInput (t : Text) (units : List Vive.Compiler.Package.Unit) where
  source : Meaning
  read : t.read = .ok source
  input : Checked
  linked : referenceProgram units = .ok input

def setup (t : Text) (units : List Vive.Compiler.Package.Unit) : Result (PackageInput t units) :=
  match read : t.read, built : referenceProgram units with
  | .error why, _ | _, .error why => .error why
  | .ok m, .ok input => .ok ⟨m,read,input,built⟩

structure Interface (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) extends PackageInput t units where
  entry : CheckedProc
  hit : input.entry name = .ok entry
  fields : codec source name = Codec.ofHeader entry.decl

local instance : DecidableEq (Result Codec) := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance

def PackageInput.inspect (p : PackageInput t units) (name : String) : Result (Interface t units name) :=
  match hit : p.input.entry name with
  | .error why => .error why
  | .ok proc =>
    if eq : codec p.source name = Codec.ofHeader proc.decl then .ok ⟨p,proc,hit,eq⟩
    else .error "source and linked command interfaces differ"

def readInterface (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) : Result (Interface t units name) := do
  (← setup t units).inspect name

theorem unlinked (failed : referenceProgram units = .error why) :
    invokeReference units name args ranges fuel = .error why := by
  simp [invokeReference,failed,bind,Except.bind]

theorem Interface.prepared (c : Interface t units name) :
    ProbeABI.prepare c.input {root := name,inputs := args} = parse t name args := by
  rw [Codec.prepare c.hit,←c.fields]
  simp [parse,c.read,bind,Except.bind]

/-- A rejected input, or an exit the command cannot expose,
    gives its exact source diagnostic for every runtime budget. -/
theorem Interface.error (c : Interface t units name) (bad : parse t name args = .error why) :
    invokeReference units name args ranges fuel = .error why := by
  simp [invokeReference,runReference,c.linked,c.prepared,bad,bind,Except.bind]

theorem Interface.unavailable (c : Interface t units name) (reject : codec c.source name = .error why) :
    invokeReference units name args ranges fuel = .error why :=
  c.error (by simp [parse,c.read,reject,bind,Except.bind])

end ViveProofs.Scheduling.Manifest
