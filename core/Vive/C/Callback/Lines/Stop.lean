-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Workers
import Vive.Core.Reference.Library.VisitLines.Cancel.Result

/-! Check the faulting closure and its forwarding body against the emitted C labels and fault continuations. This discharges the worker-agreement premise of the scanner proof for every possible invocation of the cancel handler. -/
namespace Vive.C.Callback.Lines

open Workers (Cell Path)
open Core.Reference (ByteView)
open Core.Reference.Library
open VisitLines.Cancel (receiver Trigger)

def emptyCell : State := [.word 0]

def stopPath (l : Port u sym s t) : Path :=
  let slots := args [.word (.word 0)] 0
  ⟨t.worker,modes l.alias 0,slots,none,none,⟨.fault,slots⟩⟩

structure Stop (l : Port u sym s t) : Prop where
  frame : Frame l 0
  flag : l.image.signature.exceptional = true
  code : (stopPath l).check (Workers.program u)

instance : Decidable (Stop l) := decidable_of_iff' _
  ⟨fun h => And.intro h.frame (And.intro h.flag h.code),fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

section
variable {l : Port u sym s t} (h : Stop l) (enough : Ready u n)
include h enough

theorem Stop.exec (part : Views.Descriptor) :
    Workers.invoke u Workers.pure_ n t.worker (modes l.alias 0) (args emptyCell part) =
      some ⟨⟨.fault,args emptyCell part⟩,[]⟩ :=
  (stopPath l).exec h.code (e := Workers.point part []) (by simp [Workers.Valid,stopPath])
    (by simp [Workers.Supplies,stopPath]) enough

theorem Stop.response (v : ByteView) : machine u n t.worker [input v] emptyCell = some (⟨.fault,none⟩,emptyCell) :=
  h.frame.call (after_ := emptyCell) rfl (h.exec enough (descriptor v))

theorem Stop.corresponds (t_ : Trigger p q) (parts : List ByteView)
    (ran : VisitLines.issue (VisitLines.invoke p policy q (fuel+2)) receiver mem 0 parts = .ok j) :
    l.corresponds (machine u n) state j := by
  cases parts with
  | nil =>
    cases ran
    simp [Port.corresponds]
  | cons part tail =>
    rw [VisitLines.issue,t_.invoke] at ran
    cases ran
    intro call_ in_
    cases List.mem_singleton.mp in_
    exact ⟨h.response enough part,fun _ => h.flag⟩

end

variable {l : Linked text u sym s t} (h : Stop l.toPort) (enough : Ready u n)
include h enough
theorem Stop.scan (t_ : Trigger p q) (memory_ : Reads heap d v (VisitLines.contents mem v))
    (ran : VisitLines.walk p policy q (fuel+2) receiver v mem = .ok j) :
    invoke text u s.worker (machine u n) heap emptyCell d old = some (observe state old j) :=
  l.walk memory_ ran (h.corresponds enough t_ _ ran) old

end Vive.C.Callback.Lines
