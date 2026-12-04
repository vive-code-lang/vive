-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Sites.Dispatch
import Vive.Compiler.Rendered.Releases.Inspect
import Vive.Core.Reference.Library.Execution

/-! One drop step in the issued worker and the Reference machine.
The live source slot and the typed C place hold corresponding values.
Both executions discard that value and advance to the same successor. -/
namespace ViveProofs.ABI.Resources.Sites

open Vive.Core
open Vive.Compiler.Rendered.Releases (Method Body)
open Vive.Compiler.Rendered.Resources (Destructor)
open Native.Resources.Sites (expected)
open Vive.C.Resources (Shape Payload Registry)
open Vive.C.Resources.Sites (Mode Disposal interpret basic adjusted)
open Vive.C.Mapped.Owners (Ledger)
open ViveProofs.ABI.Mapped.Owners (Paired)
open Reference (Value Memory)


open Native.Resources.Sites (Site At Required signature home)
open Vive.Compiler.Rendered.Releases (Captured Covers)
open Vive.C.Resources.Sites (Cells Transition execute)
open Vive.C (TranslationUnit)
open Vive.C.Service (Profile)
open Reference (Slots)
open Optimizer.Workers (Frame)

variable {l : Native.Lowering} {u : TranslationUnit} {f : Frame} {s : Site} {p : Profile}
variable {text : String} {mode : Mode} {raw x : Payload} {v : Value}
variable {cells : Cells} {book : Ledger} {mem : Memory}

abbrev Prepared (l : Native.Lowering) (u : TranslationUnit) (f : Frame) (s : Site) (p : Profile) :=
  Captured (Vive.C.Resources.read u.declarations) l u f s p

def Prepared.place (c : Prepared l u f s p) := c.packet.found.call.place

def Advances (g : Checked) (q : CheckedProc) (s : Site) (policy : RunPolicy) (slots : Slots)
    (stack : List Reference.Machine.Continuation) (mem : Memory) (v : Value) :=
  Reference.Machine.advance g policy ⟨q,s.pc,slots⟩ stack mem =
    .ok (.next ⟨q,s.yes,slots.set! s.receiver none⟩ stack (Reference.release v mem))

theorem source (site : At q s) (live : Reference.liveAt slots s.receiver = .ok v) :
    Advances g q s policy slots stack mem v :=
  Reference.Library.advance_step (ok := true) site.command (by simp [Reference.runOp,live,bind,Except.bind,pure,Except.pure])

def Matches (s : Site) (place : Vive.C.Scalar.Place) (mode : Mode) (x : Payload) (book : Ledger) (next : Memory)
    (t : Transition) : Prop :=
  t.destination = place ∧ t.next = Vive.C.label s.yes ∧ Observed x mode t.release ∧
    t.book = ledger book t.release ∧ Paired t.book next

variable (c : Prepared l u f s p)

theorem Prepared.location : home (l.emitter f) s.receiver = some c.place := c.packet.found.verifier.1

theorem Prepared.linked (rt : Vive.C.Mapped.Owners.Runtime.Checked p.observe text)
    (stores : Vive.C.Resources.Header.Checked text) (input : Input text c.method mode raw x v)
    (loaded : cells c.place = some raw) (prior : Paired book mem) :
    ∃ t, execute u p (signature (l.emitter f)) (Vive.C.label s.pc) (l.layout.ctype s.ty) text mode cells book = some t ∧
      Matches s c.place mode x book (Reference.release v mem) t := by
  have read := c.packet.read
  unfold Native.Resources.Sites.read at read
  obtain ⟨_,target,jump⟩ := c.packet.found.verifier
  change c.packet.found.call.symbol = expected l.layout s.ty at target
  change cells c.packet.found.call.place = some raw at loaded
  obtain ⟨out,ran,ok⟩ := input.responds stores
  refine ⟨⟨c.place,Vive.C.label s.yes,out,ledger book out⟩,?_,rfl,rfl,ok,rfl,ok.paired (input.paired prior)⟩
  simp [execute,read,loaded,target,jump,rt.read,Mapped.Owners.Header.linked rt,ran,ok.recorded,Prepared.place]

theorem Prepared.step (rt : Vive.C.Mapped.Owners.Runtime.Checked p.observe text)
    (stores : Vive.C.Resources.Header.Checked text) (input : Input text c.method mode raw x v)
    (loaded : cells c.place = some raw) (live : Reference.liveAt slots s.receiver = .ok v) (prior : Paired book mem) :
    Advances (l.emitter f).graph f.proc s policy slots stack mem v ∧
      ∃ t, execute u p (signature (l.emitter f)) (Vive.C.label s.pc) (l.layout.ctype s.ty) text mode cells book = some t ∧
        Matches s c.place mode x book (Reference.release v mem) t :=
  ⟨source c.at_ live,c.linked rt stores input loaded prior⟩

end ViveProofs.ABI.Resources.Sites
