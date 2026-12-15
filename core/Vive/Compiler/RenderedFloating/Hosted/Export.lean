-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.FloatingC.Export
import Vive.Core.Native.FloatingC.Hosted.Inspect

/-!
# Inspecting a public mixed export with synchronous providers

The wrapper and its reachable private workers come from the product
issued by the ordinary export request. All word providers have parsed
external prototypes agreeing with their ordered source arguments.
Each call to such a provider follows the separately checked C adapter
and the parameter publication maps on both statuses.
-/

namespace Vive.Compiler.RenderedFloating.Hosted

open Core Native
open Rendered (Request)
open ScalarC.Hosted (ports positions Prototype)

def Prototyped (decls : ScalarC.Hosted.Signatures) (d : Proc) :=
  match d.nativeLeaf with
  | some (.external name) => decls.lookup name = some ((positions (ports d)).map Option.isNone)
  | _ => True

instance : Decidable (Prototyped decls d) := by unfold Prototyped; split <;> infer_instance

def Linked (p : Checked) (ds : List String) :=
  ∀ q ∈ p.procs, Prototyped (C.Scalar.Foreign.declarations ds) q.decl

instance : Decidable (Linked p ds) :=
  let headers := C.Scalar.Foreign.declarations ds
  inferInstanceAs (Decidable (∀ q ∈ p.procs, Prototyped headers q.decl))

structure IssuedExport (p : Checked) (root : String) (output : Result C.Export) where
  product : C.Export
  emitted : output = .ok product
  call : FloatingC.Export.Public p root product FloatingC.Hosted.Connects
  linked : Linked p product.unit.declarations

theorem prototype (cert : IssuedExport p root output) (a : FloatingC.Hosted.WordAdapter p cert.product.unit name symbol) :
    Prototype cert.product.unit.declarations a.handler := by
  have found : p.procs.find? (·.decl.name == name) = some a.proc := by simpa using a.selected
  have known := cert.linked _ (List.mem_of_find?_eq_some found)
  simpa [Prototyped,a.external,Prototype,ScalarC.Hosted.Matches,a.shape.1] using known

def readPublic (graph : Checked) (name : String) (output : Result C.Export) : Result (IssuedExport graph name output) := do
  match output with
  | .error why => throw why
  | .ok product =>
    let some wrapper := FloatingC.Export.locate? product | throw "missing public mixed wrapper"
    let image ← FloatingC.Hosted.inspect graph name wrapper.adapter.call.target product.unit
    let call ← wrapper.attach image
    if h : Linked graph product.unit.declarations then return ⟨product,rfl,call,h⟩
    else throw "missing matching word provider prototypes in the public C unit"

def issue (input graph : Checked) (root : String) (r : Request) := readPublic graph root (r.emit input root)

end Vive.Compiler.RenderedFloating.Hosted
