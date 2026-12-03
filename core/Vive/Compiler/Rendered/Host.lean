-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.MappedC.Bodies.Entry
import Vive.Core.Native.MappedC.Declarations
import Vive.Core.Reference.Host

/-!
# Read an issued C export with immutable host objects

For generated layouts the schema supplies the names of the physical
members and their record types. For client layouts the caller supplies
these through its binding. The same parser checks both against the
actual public wrapper and the worker group of the Reference host API.
-/
namespace Vive.Compiler.Rendered.Host
open Core Native
open MappedC.Bodies (inventory Entry attach)
open HostView.C (Binding)

def defaults (start : String) (rs : List Record) : Binding where
  types := Std.HashMap.ofList <| rs.map fun r => (r.name,HostView.C.recordType start r.name)
  fields := Std.HashMap.ofList <| rs.map fun r =>
    let fields := r.fields.map fun f =>
      (f.name,HostView.C.Field.mk r.name f.name (HostView.C.member f.name) .value)
    (r.name,Std.HashMap.ofList fields)

def mapping (req : Request) (rs : List Record) :=
  match req.options.cBinding with
  | some b => b
  | none => defaults (if req.embedded then embeddedPrefix req.symbol else "vv_") rs

structure Artifact (input : Checked) (name : String) (req : Request) (output : Result C.Export) where
  graph : Checked
  selected : ∃ ns, input.prepareRoots name = .ok (graph,ns)
  proc : CheckedProc
  found : graph.procedure name = .ok proc
  binding : Binding
  mapped : binding = mapping req graph.records
  product : C.Export
  emitted : output = .ok product
  types : MappedC.Declarations.Complete req.options.cBinding.isSome ⟨graph.records,binding⟩ proc product
  result : MappedC.Public graph.records binding proc (req.options.valueRoots.contains req.symbol) product

def readArtifact (input : Checked) (name : String) (req : Request) (output : Result C.Export) :
    Result (Artifact input name req output) :=
  match selected : input.prepareRoots name with
  | .error why => .error why
  | .ok (graph,ns) =>
    match found : graph.procedure name with
    | .error why => .error why
    | .ok proc =>
      match output with
      | .error why => .error why
      | .ok unit => do
        let b := mapping req graph.records
        let types ← MappedC.Declarations.check req.options.cBinding.isSome ⟨graph.records,b⟩ proc unit
        let parsed ← MappedC.read graph.records b proc (req.options.valueRoots.contains req.symbol) unit
        return ⟨graph,⟨ns,selected⟩,proc,found,b,rfl,unit,rfl,types.down,parsed⟩

def fields (d : Proc) := (vacantParams d.args.zipIdx).filter (fun (s,_) => d.liveOnExit true s)

def InOrder (d : Proc) (n k : Nat) :=
  (fields d).map Prod.snd = (List.range k).map (n+·)

instance : Decidable (InOrder d n k) := by unfold InOrder; infer_instance

structure Head (e : Artifact input name req output) where
  host : HostEntry
  made : prepareHostEntry input name = .ok host
  ordinary : host.program.procs.any Capabilities.usesSchedule = false
  outputs : InOrder host.proc.decl e.result.image.wrapper.arity e.result.image.count

def prepare (e : Artifact input name req output) : Result (Head e) :=
  match made : prepareHostEntry input name with
  | .error why => .error why
  | .ok host =>
    if h : host.program.procs.any Capabilities.usesSchedule = false ∧
        InOrder host.proc.decl e.result.image.wrapper.arity e.result.image.count then
      .ok ⟨host,made,h.1,h.2⟩
    else .error "expected an ordinary host entry with ordered fresh word results"

structure Image (e : Artifact input name req output) extends Head e where
  worker : Entry (inventory host.program e.binding e.product.unit.definitions) name e.result.image.wrapper

def direct (h : Head e) : Result (Image e) := do
  let worker ← attach (inventory h.host.program e.binding e.product.unit.definitions) _ e.result.image.wrapper
  return ⟨h,worker⟩

def inspect (e : Artifact input name req output) : Result (Image e) := do
  direct (← prepare e)

end Vive.Compiler.Rendered.Host
