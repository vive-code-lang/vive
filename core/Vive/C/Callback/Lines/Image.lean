-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Windows

/-! Link the selected host definition to the selected C adapter and the byte-view profile. The coupled invocation first reads the parsed adapter, submits its actual inputs and then runs the parsed host loop. -/
namespace Vive.C.Callback.Lines

open Views (Descriptor Heap)
open Core.Reference.Library.VisitLines (windows Window)

def One (s : Profile) := s.inputs.map Input.view = [true] ∧ s.raw = [⟨"uint8_t",true,true⟩,sizeType]

instance : Decidable (One s) := by unfold One; infer_instance

structure Port (unit : TranslationUnit) (symbol : String) (outer inner : Profile) where
  image : Image unit symbol outer inner
  sent : One outer
  got : One inner

def port (i : Image u sym s t) : Option (Port u sym s t) :=
  if h : One s ∧ One t then some ⟨i,h.1,h.2⟩ else none

structure Linked (text : String) (unit : TranslationUnit) (symbol : String) (outer inner : Profile)
    extends Port unit symbol outer inner where
  host : Provider text symbol

def Port.link (p : Port u sym s t) (text : String) : Option (Linked text u sym s t) :=
  (capture text sym).map (⟨p,·⟩)

def link (text : String) (i : Image u sym s t) := (port i).bind (·.link text)

variable (l : Linked text u sym s t)

include l in
theorem Linked.exec (ag : Reads heap d v bytes) (m : Machine Pointer σ) :
    invoke text u s.worker m heap ctx d old =
      chain l.image.adapter m old l.host.sentinel ((windows bytes).map (Window.view v)) 0 ctx false := by
  have fit : Fits s.inputs [operand d] := l.sent.1
  have send_ := l.image.aligned.contract.send fit
  have castLen : d.len.toNat.toUInt64 = d.len := by simp
  unfold invoke
  rw [l.image.found]
  change call text l.image.adapter m heap ctx [operand d] old = _
  unfold call
  rw [send_,l.image.aligned.name,l.host.parsed]
  simp only [flat,operand,Data.raw,List.flatMap_cons,List.flatMap_nil,List.append_nil,bind,Option.bind,castLen]
  exact ag.initial _ _

theorem Linked.ready (v : Core.Reference.ByteView) :
    l.image.adapter.callback.pack (flat [input v]) = some [input v] :=
  l.image.aligned.contract.pack l.got.1

end Vive.C.Callback.Lines
