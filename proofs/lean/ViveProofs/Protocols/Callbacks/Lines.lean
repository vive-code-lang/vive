-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Binding
import Vive.C.Callback.Lines.Simulation
import ViveProofs.Renderer.Views.Pointers

/-! Capture the actual linked host loop and relate its C pointer arithmetic to the supplied byte descriptor. The host uses the emitted callback adapter. Agreement of worker replies is required only along the completed source journal. -/
namespace ViveProofs.Protocols.Callbacks

open Vive Core.Reference
open C.Callback.Lines (Reads Pointer Linked Represent observe)
open Renderer.Views (Encodes Backed)
open Vive.Core.Reference.Library

structure Scan (hostText : String) (files : Source.Files) (req : Compiler.Rendered.Request) (root provider : String) where
  issued : Issued files req root provider
  linked : Linked hostText issued.product.output.unit issued.binding.symbol issued.outer issued.target

def scan (hostText : String) (files : Source.Files) (req : Compiler.Rendered.Request) (root provider : String) :
    Core.Result (Scan hostText files req root provider) := do
  let i ← certify files req root provider
  let some l := C.Callback.Lines.link hostText i.binding.image | throw ("incompatible scanner " ++ i.binding.symbol)
  return ⟨i,l⟩

theorem reads (enc : Encodes d v) (backed : Backed m v) : Reads m.regions d v (VisitLines.contents m v) := by
  refine ⟨by simp [enc.length],?_,?_⟩
  · intro nonempty
    rcases enc.location with pos|⟨_,zero⟩
    · exact ⟨_,(ByteRegion.stored_get _ _).symm,pos⟩
    exact (nonempty (by simp [VisitLines.contents,zero])).elim
  · intro pos lt
    have bound : pos.toNat < v.length := enc.length ▸ UInt64.lt_iff_toNat_lt.mp lt
    rw [enc.read (backed.live bound) bound,VisitLines.get bound]

theorem Scan.walk (s : Scan hostText files req root provider) (machine_ : C.Callback.Machine Pointer σ)
    (rep : Represent σ) (view : Encodes d v) (backed : Backed m v)
    (source : VisitLines.walk s.issued.product.program policy s.issued.binding.target fuel ctx v m = .ok j)
    (actual : s.linked.corresponds machine_ rep j) (previous : Option UInt64) :
    C.Callback.Lines.invoke hostText s.issued.product.output.unit s.issued.outer.worker machine_ m.regions
      (rep (some ctx)) d previous = some (observe rep previous j) :=
  s.linked.walk (reads view backed) source actual previous

end ViveProofs.Protocols.Callbacks
