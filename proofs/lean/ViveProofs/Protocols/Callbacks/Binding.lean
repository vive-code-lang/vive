-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding

/-! Capture one provider and its callback in the actual translation unit emitted for a checked source. Invocation preserves raw arguments, the worker journal, edits of the receiver and staged publication for every finite synchronous host dialogue. -/
namespace ViveProofs.Protocols.Callbacks

open Vive
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product Binding profile produce)
open C.Callback (Fits Machine Host Script Data Raw Allowed Journal Slot)

structure Issued (files : Source.Files) (req : Request) (root provider : String) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  binding : Binding product.program product.module_ product.output.unit provider

def certify (files : Source.Files) (req : Request) (root provider : String) : Core.Result (Issued files req root provider) :=
  match checked : Compiler.fromFiles files with
  | .error why => .error why
  | .ok input => do
    let p ← produce req input root
    return ⟨input,checked,p,←p.bind provider⟩

variable (s : Issued files req root provider)

def Issued.outer := profile s.product.module_ s.binding.provider.decl s.binding.provider.decl.callbackWidth
def Issued.target := profile s.product.module_ s.binding.target.decl s.binding.provider.decl.callbackWidth

theorem Issued.dialogue (script : Script (Data α)) (host : Host α) (m : Machine α σ)
    (fit : Fits s.outer.inputs args)
    (issued : host s.binding.symbol (C.Callback.flat args) = some script.encode)
    (safe : Allowed s.target.inputs s.binding.image.signature.exceptional (m s.target.worker) script state) :
    C.Callback.invoke s.product.output.unit s.outer.worker host m state args old =
      C.Callback.dialogue (m s.target.worker) old script state :=
  s.binding.image.invoke script m host fit issued safe

theorem Issued.first_fault (m : Machine α σ) (fit : Fits s.target.inputs args)
    (exceptional : s.binding.image.signature.exceptional = true)
    (response : m s.target.worker args state = some (r,after_)) (fault_ : r.status = .fault)
    (retry : Bool → Slot → Script (Raw α)) :
    s.binding.image.adapter.run m result (.call (C.Callback.flat args) previous retry) state false =
      some ⟨[⟨args,state,r,after_⟩],after_,⟨.fault,result⟩⟩ :=
  s.binding.image.first_fault m fit exceptional response fault_ retry

end ViveProofs.Protocols.Callbacks
