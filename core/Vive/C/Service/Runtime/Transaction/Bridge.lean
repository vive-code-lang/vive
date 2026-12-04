-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Transaction.Parser
import Vive.C.Service.Body.Requests

/-!
# Operations and reports in the emitted worker

A transaction request updates exactly the two raw fields. The
stored result of a delivered submission survives a lost ack.
The worker branches on the Boolean returned by the parsed
helper. The formatter publishes the same ID and receipt.
-/
namespace Vive.C.Service.Runtime.Transaction

open Vive.Runtime.Service (RunOptions)

def invoke (header : String) (mode : Bool) (cfg : RunOptions) (s : State) (call : Call) :=
  (Parser.read header mode).map fun k => k.invoke cfg s call

theorem Certificate.invoked (ok : Certificate header mode) :
    invoke header mode cfg s c = some ((Kernel.standard mode).invoke cfg s c) := by simp [invoke,ok.read]

def ofRequest : Body.Request → Option Call
  | .poll => some .poll
  | .submit => some .submit
  | .reconcile => some .reconcile
  | .abandon => some .abandon
  | _ => none

def install (s : State) (w : Body.World) := {w with libraries := {w.libraries with applied := s.applied,receipt := s.receipt}}

def respond (header : String) (mode : Bool) (cfg : RunOptions) (a : Body.Active) (call : Call)
    (yes no : String) : Option Body.Status := do
  let (reply,next) ← invoke header mode cfg (snapshot a.world.libraries) call
  return a.jump (install next a.world) (if (← reply) then yes else no)

theorem Certificate.response (ok : Certificate header mode) (site : ofRequest op = some call) :
    respond header mode cfg a call y n = (Body.react a y n op).run cfg := by
  unfold respond
  rw [ok.invoked]
  cases op <;> cases site <;> try rfl
  cases cfg with
  | mk allocation branch deny io cancel deliver ack => cases deliver <;> cases ack <;> rfl

theorem Certificate.finished (ok : Certificate header mode) (a : Body.Active) :
    (invoke header mode cfg (snapshot a.world.libraries) (.finish accepted)).map
      (fun out => {a with world := install out.2 a.world}) = Body.Prefix.run a (.commit accepted) := by
  rw [ok.invoked]
  rfl

def report (header : String) (mode : Bool) (libs : Libraries) :=
  (Parser.read header mode).bind fun k => k.report (snapshot libs)

theorem Certificate.reported (ok : Certificate header true) (libs : Libraries) (out : Report) :
    libs.publish out .transaction = .ok {out with transaction := report header true libs} := by
  rw [report,ok.read]
  rfl

end Vive.C.Service.Runtime.Transaction
