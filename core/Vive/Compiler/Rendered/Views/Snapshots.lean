-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Public.Snapshots
import Vive.Compiler.Rendered.Views
import Vive.Core.Native.ObjectC.Body

namespace Vive.Compiler.Rendered.Views.Snapshots
open Core Native
open C.Views (Mode)
open C.Views.Snapshots (Adapter)
open Reference.FrameOccupancy.Composition (layout)

def offered (q : CheckedProc) :=
  let xs := q.decl.args
  xs.any (fun s => s.ty.octetCarrier.isByteView) &&
    xs.getLast?.any (fun s => !s.live && q.decl.liveOnExit true s && (s.ty matches .named ..)) &&
    xs.dropLast.all (fun s => s.live && !s.hostEdit && (ViewC.kind? s.ty).isSome)

def aggregateType (records : List Record) (t : Ty) :=
  layout records t matches .product _ | .choice _

def Signature (records : List Record) (q : Proc) (a : Adapter) :=
  ViewC.layoutOf q (aggregateType records) = some (a.inputs.map Mode.kind,1) ∧ ¬q.args.any Slot.hostEdit

instance : Decidable (Signature rs q a) := by unfold Signature; infer_instance

def spans (s : Adapter) := C.Views.regions (s.inputs.map Mode.kind) 0 ++ [.view s.inputs.length true]

def calls (a : Adapter) (w : C.Views.Worker) :=
  w.params.map (·.mode) == a.inputs ++ [Mode.mk .aggregate true] &&
    w.params.getLast?.bind (·.alias) == some a.alias

structure Header (source : Checked) (root symbol : String) (product : C.Export) where
  adapter : Adapter
  read : product.unit.definitions.getLast?.bind C.Views.Snapshots.parse = some adapter
  named : adapter.name = symbol
  proc : CheckedProc
  selected : source.findProc? root = some proc
  original : Signature source.records proc.decl adapter
  bounds : adapter.bounds = ObjectC.inputBounds proc.decl
  covers : C.Views.Covers (spans adapter) adapter.tests

def header (source : Checked) (root symbol : String) (u : C.Export) : Result (Header source root symbol u) := do
  let some ⟨q,hit⟩ := (source.findProc? root).attach | throw "missing byte-view source"
  let some ⟨a,read⟩ := (u.unit.definitions.getLast?.bind C.Views.Snapshots.parse).attach
    | throw "expected an initialized snapshot and one store on success"
  if ok : a.name = symbol ∧ Signature source.records q.decl a ∧
      a.bounds = ObjectC.inputBounds q.decl ∧ C.Views.Covers (spans a) a.tests then
    return ⟨a,read,ok.1,q,hit,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  throw "different byte-view snapshot entry, address checks or input bounds"

structure Entry (source : Checked) (root symbol : String) (product : C.Export)
    extends Header source root symbol product where
  body : Body source root adapter.target product.unit
  worker : Signature body.graph.records body.image.proc.decl adapter
  actuals : calls adapter body.image.definition.worker

def inspect (e : Header source root symbol u) (optimized : Candidate)
    (types := Typing.certify source root) : Result (Entry source root symbol u) := do
  let b ← readBody source root e.adapter.target u.unit optimized types
  if ok : Signature b.graph.records b.image.proc.decl e.adapter ∧ calls e.adapter b.image.definition.worker then
    return ⟨e,b,ok.1,ok.2⟩
  throw "different snapshot or worker arguments"

end Vive.Compiler.Rendered.Views.Snapshots
