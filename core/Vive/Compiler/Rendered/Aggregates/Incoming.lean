-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Snapshots
import Vive.Core.Native.ObjectC.Body
import Vive.Compiler.Rendered.Aggregates.Worker

namespace Vive.Compiler.Rendered.Aggregates.Incoming
open Core Native.MappedC Native.MappedC.Bodies
open C.Mapped.Body.Public (Formal)
open C.Mapped.Body.Snapshots (Adapter Check TestCase)

private def members (p : Checked) : Nat → Ty → C.Objects.Path → List (C.Objects.Path × Nat) → Option (List TestCase)
  | 0,_,_,_ => none
  | n+1,.named name args,path,gates => do
    let r ← p.findRecord? name
    let fields (active : List (C.Objects.Path × Nat)) (fs : List (Field × Nat)) := fs.flatMapM fun (f,i) =>
      members p n f.ty (.member path (C.memberName i)) active
    if r.cases.isEmpty then fields gates (r.fieldsAt args).zipIdx
    else
      let arms ← (r.casesAt args).zipIdx.flatMapM fun ((_,fs),tag) => fields (gates ++ [(path,tag)]) fs
      return ⟨gates,.tags path r.cases.length⟩ :: arms
  | _,t,path,gates => some ((Native.ObjectC.tests t).map fun test => ⟨gates,.field path test⟩)

def admission (p : Checked) (d : Proc) (a : Adapter) (depth : Nat) : Option (List TestCase) := do
  guard (!d.args.any Slot.hostEdit)
  guard (d.args.zipIdx.all fun (x,i) => x.live == decide (i < a.inputs.length))
  (a.inputs.zip d.args).flatMapM fun (f,s) => do
    let path := C.Objects.Path.variable f.name
    if f.value.isSome then
      guard (s.ty matches .named ..)
      return ⟨[],.ready f.name⟩ :: (← members p depth s.ty (.member (.point path) "value") [])
    let some ty := C.Scalar.CType.parse? f.type_ | none
    if s.ty == .boolean then
      guard (ty == .boolean)
      return []
    let domain ← s.ty.intDomain?
    guard (ty == .fixed domain.rep)
    return (Native.ObjectC.restrictions domain).map fun test => ⟨[],.field path test⟩

def carrier (a : Formal) : C.Mapped.Body.CType → Bool
  | .product alias _ => a.value == some alias
  | ty => a.value.isNone && (C.Scalar.CType.parse? a.type_).bind C.Mapped.Body.CType.scalar == some ty

def calls (a : Adapter) (w : C.Mapped.Body.Function) :=
  a.target == w.name && w.params.map C.Mapped.Body.Variable.pointer == a.pointers ++ [true] &&
  (a.inputs.zip w.params).all (fun (v,p) => carrier v p.ty) &&
    w.params[a.inputs.length]?.any (fun slot => a.stage.accepts slot.ty)

def Form (src : Checked) (d : Proc) (w : Context) (a : Adapter) (t : Logical) :=
  let n := a.inputs.length
  d.args.length = n+1 ∧ w.proc.decl.args.length = n+1 ∧ (n,t) ∈ results w.proc true ∧
  d.args[n]?.bind (logical ∘ (·.ty)) = some t ∧ calls a w.worker ∧
  admission src d a (w.types.entries.length+1) = some a.checks

instance : Decidable (Form src d w a t) := by unfold Form; infer_instance

structure Call (src low : Checked) (name : String) (u : C.Export) (test : C.Scalar.StatusTest := .nonzero) where
  adapter : Adapter
  parsed : u.unit.definitions.getLast?.bind C.Mapped.Body.Snapshots.parse = some adapter
  named : adapter.name = u.symbol
  status : adapter.status = test
  worker : Worker src low name adapter.target u.unit test
  result : Logical
  form : Form src worker.declaration worker.context adapter result

def read (src low : Checked) (name : String) (u : C.Export) (choices : List Optimization.Worker := []) :
    Result ((test : C.Scalar.StatusTest) × Call src low name u test) := do
  match parsed : u.unit.definitions.getLast?.bind C.Mapped.Body.Snapshots.parse with
  | none => throw "expected an adapter taking snapshots"
  | some a =>
    let w ← Worker.read src low name a.target u.unit choices a.status
    let d := w.declaration
    let some t := d.args[a.inputs.length]?.bind (logical ∘ (·.ty)) | throw "unsupported public result"
    if h : a.name = u.symbol ∧ Form src d w.context a t then
      return ⟨a.status,a,parsed,h.1,rfl,w,t,h.2⟩
    throw "public snapshot admission or worker signature differs"

end Vive.Compiler.Rendered.Aggregates.Incoming
