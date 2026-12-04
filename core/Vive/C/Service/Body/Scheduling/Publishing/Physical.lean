-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Result
import Vive.C.Service.Runtime.Verify

/-!
# The raw publication header at each side of the handoff

Interpret the supplied C helper definitions in the chosen
preprocessor profile. A report read in the emitted worker has
an earlier successful acquire and a protected publication of
the same literal. The latter sends a single notification.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

def Mark.frame (e : Mark) : Runtime.Frame :=
  let value := match e.cmd with | .publish n => n | _ => 0
  {publication := e.before,args := {decimal := value}}

def Signal (files : Runtime.Files) (mode : Bool) (e : Mark) (n : Nat) :=
  e.cmd = .publish n ∧ ∃ f, Runtime.invoke files mode .publish e.frame = some (.ok (.returned (some true) f)) ∧
    f.publication = e.next ∧ f.publication.first = some n ∧ f.wakes = [⟨.publication,false⟩]

def Grant (files : Runtime.Files) (mode : Bool) (e : Mark) (n : Nat) :=
  e.cmd = .acquire ∧ e.before.first = some n ∧
    Runtime.invoke files mode .acquire e.frame = some (.ok (.returned (some true) e.frame))

def Read (files : Runtime.Files) (mode : Bool) (e : Mark) (n : Nat) :=
  e.cmd = .read ∧ ∃ f, Runtime.invoke files mode .read e.frame = some (.ok (.returned none f)) ∧
    f.publication = e.next ∧ f.publication.observed = some n

variable (cert : Runtime.Certificate files mode) {e : Mark}
include cert

theorem Mark.signal (ok : e.wake = some n) : Signal files mode e n := by
  cases kind : e.cmd <;> simp [Mark.wake,kind] at ok
  obtain ⟨cold,rfl⟩ := ok
  simp [Signal,cert.invoked,Runtime.transition,Runtime.Publication.publish,Mark.frame,kind,cold,Mark.next,Runtime.Frame.wake]

theorem Mark.grant (ok : e.acquired = some n) : Grant files mode e n := by
  obtain ⟨cmd,value⟩ := Mark.granted ok
  exact ⟨cmd,value,by simp [cert.invoked,Runtime.transition,Runtime.Publication.acquire,Mark.frame,value]⟩

theorem Mark.read (op : e.cmd = .read) (has : e.before.first = some n) : Read files mode e n := by
  unfold Read
  simp [op,cert.invoked,Runtime.transition,Runtime.Publication.read,Mark.frame,Mark.next,has]

theorem Receipt.header {read : Mark} (r : Receipt s (past ++ read::future) t) (at_ : read.cmd = .read) :
    ∃ n prior acq peers, past = prior ++ acq::peers ∧
      (∃ pub ∈ prior, Signal files mode pub n) ∧ Grant files mode acq n ∧
      acq.lane = read.lane ∧ (∀ e ∈ peers, diverges read.lane e.lane) ∧ Read files mode read n := by
  obtain ⟨n,prior,acq,peers,order,⟨pub,mem,issued⟩,same,got,others,current⟩ := r.rendezvous at_
  exact ⟨n,prior,acq,peers,order,⟨pub,mem,Mark.signal cert issued⟩,
    Mark.grant cert got,same,others,Mark.read cert at_ current⟩

end Vive.C.Service.Body.Scheduling.Publishing
