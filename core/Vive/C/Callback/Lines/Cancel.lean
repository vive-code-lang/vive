-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Client
import Vive.C.Callback.Lines.Stop

/-! Check the complete client of a faulting callback. Its C caller accepts an ordinary refusal with its source-selected fallback, propagates an exceptional return and consumes the successful staged total. When linked to the supplied C scan, only the empty input returns successfully. -/
namespace Vive.C.Callback.Lines

open Core.Reference.Library
open VisitLines.Cancel (receiver Trigger)
open Views (Descriptor Heap)
open Workers (Path Term)
namespace Cancel

def self : Workers.Symbols := [.word (.word 0)]

def total (code : Status) (word : W) := if code = .success then some word else none

def returned (code : Status) := if code = .fault then Status.fault else .success

def output (fallback word : W) : Status → Option W
  | .fault => none
  | .failure => some fallback
  | .success => some word

def path (l : Port u symbol s t) (name : String) (fallback : UInt64) (code : Status) : Path :=
  let result := Term.cell 0
  let offer := Workers.Offer.mk (modes l.alias 0) (leaf s.worker self self 0 code (total code result))
  callPath name none offer (returned code) (output (.word fallback) result code)

structure Client (l : Port u sym s t) (name : String) (fallback : UInt64) : Prop where
  callback : Stop l
  success : (path l name fallback .success).check (Workers.program u)
  refused : (path l name fallback .failure).check (Workers.program u)
  fault : (path l name fallback .fault).check (Workers.program u)

instance : Decidable (Client l name fallback) := decidable_of_iff' _
  ⟨fun h => And.intro h.callback (And.intro h.success (And.intro h.refused h.fault)),fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

def issued (key : String) (d : Descriptor) (code : Status) (word : UInt64) :=
  leaf key emptyCell emptyCell d code (total code word)

def answer (key : String) (d : Descriptor) (code : Status) (fallback word : UInt64) : Workers.Answer UInt64 Descriptor :=
  ⟨⟨returned code,publicArgs d none (output fallback word code)⟩,[issued key d code word]⟩

section
variable {l : Port u sym s t} (ready : Ready u n) (c : Client l name fallback)

include ready c in
theorem Client.reply {h : Workers.Host UInt64 Descriptor} (code : Status) (word : UInt64)
    (supply : h s.worker (modes l.alias 0) (args emptyCell d) = some (issued s.worker d code word).returned) :
    Workers.invoke u h n name (publicModes false) (publicArgs d none none) = some (answer s.worker d code fallback word) := by
  let p := path l name fallback code
  let env := Workers.point d [word]
  have offered : Workers.Supplies env p.offer h := by
    intro t h
    cases h
    cases code <;> exact supply
  have test : Workers.Valid env p.side := by simp [Workers.Valid,p,path,callPath]
  have works : p.check (Workers.program u) := by
    cases code
    · exact c.refused
    · exact c.success
    · exact c.fault
  have result := p.exec works test offered ready
  cases code <;> exact result

def status (v : Core.Reference.ByteView) := if v.length = 0 then Status.success else .fault

end

variable {l : Linked text u sym s t} (ready : Ready u n) (c : Client l.toPort name fallback)
include ready

theorem supplied (callback : Stop l.toPort) (t_ : Trigger p q)
    (ag : Reads heap d v (VisitLines.contents mem v)) (policy : Core.RunPolicy) :
    host text u n heap s.worker (modes l.alias 0) (args emptyCell d) = some (issued s.worker d (status v) 0).returned := by
  cases h : VisitLines.views mem v with
  | nil =>
    rw [status,if_pos (VisitLines.empty.mp h)]
    have ran : VisitLines.walk p policy q 2 receiver v mem = .ok ⟨[],.returned receiver (some 0),mem⟩ := by
      rw [VisitLines.walk,h]; rfl
    exact callback.frame.supplies (callback.scan (l := l) ready t_ ag (fuel := 0) ran)
  | cons part tail =>
    have present : v.length ≠ 0 := by intro z; rw [VisitLines.empty.mpr z] at h; cases h
    rw [status,if_neg present]
    have ran := t_.first_call (policy := policy) 0 h
    exact callback.frame.supplies (callback.scan ready t_ ag ran)

include ready c in
theorem Client.run (t_ : Trigger p q) (ag : Reads heap d v (VisitLines.contents mem v)) (policy : Core.RunPolicy) :
    Lines.run text u heap n name (publicModes false) (publicArgs d none none) = some (answer s.worker d (status v) fallback 0) :=
  c.reply ready _ _ (supplied ready c.callback t_ ag policy)

end Cancel

end Vive.C.Callback.Lines
