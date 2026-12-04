-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Missing
import ViveProofs.Expressions.History.Selected

/-! The public endpoints of a copyable value entry include the
    restored borrowed descriptors. Every finite endpoint carries
    its full receipt list. If execution cannot advance, the source
    is waiting at an unanswered native request in the reported
    memory and host state. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Values
open Lexical (Packet resultWidth)
open Lexical.Borrowed (aligned callArgs returned Actuals)
open Lexical.SmallStep (Returns)
open Lexical.SmallStep.Requested (intercept prefix_iff)

abbrev ResultValue := Option Packet

def ports (xs : Actuals) (fmt : Lexical.Encoding) (q : CheckedProc) : Interface ResultValue :=
  ⟨callArgs xs (resultWidth q),fun val ok slots => aligned q xs ∧ ok = fmt.flag val ∧ fmt.exposed xs.length (resultWidth q) val slots ∧ returned xs slots⟩

private theorem published : finite g policy o q (ports xs fmt q) w (.result v) z ↔
    Lexical.Borrowed.executes g q policy o xs w v z fmt := by
  constructor
  · rintro ⟨_,slots,⟨admitted,rfl,exposed,back⟩,run⟩
    exact ⟨admitted,slots,run,exposed,back⟩
  · rintro ⟨admitted,slots,run,exposed,back⟩
    exact ⟨_,slots,⟨admitted,rfl,exposed,back⟩,run⟩

def point (p : Lexical.Borrowed.Program) (en : Bool) (k : Option String) (o : Provider.Oracle σ)
    (name : String) (xs : Actuals) (w : World σ) (e : End ResultValue) (z : World σ) :=
  let source := p.on (.host en o k)
  match e with
  | .result value => Returns source name xs w value z
  | .request leaf args => Lexical.SmallStep.Intent.seeks source (intercept k (Protocol.atRequest leaf args z)) name xs w
  | .fault _ => False
  | .blocked => Lexical.SmallStep.Intent.seeks source (intercept k (lacking o z)) name xs w

def describes (p : Lexical.Borrowed.Program) (en : Bool) (k : Option String) (o : Provider.Oracle σ) (name : String)
    (xs : Actuals) (w : World σ) : Observation ResultValue σ → Prop
  | .at_ log e z => point p en k (logging o) name xs (recorded w []) e (recorded z log)
  | .forever t => History.Source.history p en k o name xs w t

variable {en nom : Bool} {policy : RunPolicy} {o : Provider.Oracle σ} {w z : World σ}
  (c : Lexical.Borrowed.Certificate p g name target ds en nom fmt k)
  (valid : Lexical.SmallStep.Inputs c xs) (supplied : Lexical.Launch.supplies g k (en → Lexical.HostFrame.conforms g o))
include c valid supplied

theorem ends : point (p.serial policy ds) en k o name xs w e z ↔
    finite g policy o c.entry.proc (ports xs fmt c.entry.proc) w e z := by
  cases e with
  | result v =>
    rw [published]
    exact Protocol.selected (obs := .result v z) c valid supplied
  | request leaf args => exact prefix_iff c valid supplied
  | fault why =>
    change _ ↔ Provider.Interrupted _ _ _ _ _ _ _ (.fault why) _ _
    rw [Provider.Interrupted.fault_iff]
    exact Protocol.selected (obs := .fault why z) c valid supplied
  | blocked => exact (prefix_iff c valid supplied).trans (unresolved c valid supplied)

theorem selected : describes (p.serial policy ds) en k o name xs w obs ↔
    reference g policy o c.entry.proc (ports xs fmt c.entry.proc) w obs := by
  cases obs with
  | at_ => exact ends c valid (retains supplied)
  | forever => exact History.selected c valid supplied

end Values

end ViveProofs.Expressions.Behavior
