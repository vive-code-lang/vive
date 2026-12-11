-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Report
import Vive.Compiler.Service.Worker.Schedules.Inspect
import Vive.Compiler.Service.Launch

/-!
# FIFO observations of the emitted worker in each native profile

For every lane selection and creation outcome, relate the
actual reached effects to a trace of the parsed mutex bodies.
Each logical output is its corresponding physical receive.
-/
namespace Vive.Compiler.Service.Worker.Channel

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling
open Runtime.Service (RunOptions)

abbrev Certificate (defs : Definitions) (main : C.Service.Wrapper) :=
  Schedules.Inspected defs main (Messages.monitor defs)

def collect (defs : Definitions) (main : C.Service.Wrapper) : Option (PLift (Certificate defs main)) := do
  guard (main.channel.isSome || Messages.uses defs)
  Schedules.inspect defs main (Messages.monitor defs) Worker.fuel

variable {defs : Definitions} {main : C.Service.Wrapper}

theorem Certificate.records (proof : Certificate defs main) (h : C.Service.Runtime.Certificate files mode)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Messages.Recorded files mode defs main.input cfg pick n es t :=
  Messages.records h (proof cfg).choose_spec pick n

theorem Certificate.mutex (proof : Certificate defs main) (h : C.Service.Runtime.Certificate files mode)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t lanes, Starting.run defs cfg main pick n = some t ∧ Messages.Recorded files mode defs main.input cfg pick n es t ∧
      C.Service.Runtime.Mutex.Trace files mode .channel lanes (.vacant (Messages.project mode (Messages.initial main.input)))
        (Messages.invoked es) (.vacant (Messages.project mode (Messages.view t.2))) := by
  obtain ⟨es,t,ran,trace⟩ := proof.records h cfg pick n
  have keep := trace
  obtain ⟨_,_,_,log⟩ := trace
  obtain ⟨lanes,steps⟩ := log.realizes
  exact ⟨es,t,lanes,ran,keep,steps⟩

theorem Certificate.payloads (proof : Certificate defs main) (h : C.Service.Runtime.Certificate files true)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Messages.Recorded files true defs main.input cfg pick n es t ∧
      Messages.Payloads es (Messages.view t.2) ∧ t.2.libraries.fifo.report = .ok (Messages.expected es t.2.libraries.fifo.rx) := by
  obtain ⟨es,t,ran,trace⟩ := proof.records h cfg pick n
  have keep := trace
  obtain ⟨_,_,_,log⟩ := trace
  have payloads := log.payloads h
  exact ⟨es,t,ran,keep,payloads,payloads.report⟩

theorem Certificate.header (proof : Certificate defs main) (h : C.Service.Runtime.Certificate files true)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Messages.Recorded files true defs main.input cfg pick n es t ∧
      C.Service.Runtime.Format.channel files (Messages.view t.2) = some (Messages.expected es t.2.libraries.fifo.rx) ∧
      Messages.received es ++ Messages.unconsumed es = Messages.sent es ∧ (Messages.unconsumed es).length ≤ 1 := by
  obtain ⟨es,t,ran,trace,payloads,_⟩ := proof.payloads h cfg pick n
  exact ⟨es,t,ran,trace,payloads.header h,payloads.prefix_,payloads.one⟩

theorem Certificate.called (proof : Certificate defs main) (h : C.Service.Runtime.Certificate files mode)
    (reached : Starting.run defs cfg main pick n = some s)
    (next : (step defs i b s).run cfg = some z)
    (site : ((statement (s.1.locate (s.1.route i))).bind Messages.atSite).isSome) :
    ∃ op e, Messages.issue mode s (s.1.route i) cfg.channelIO = some (op,e) ∧
      C.Service.Runtime.invoke files mode e.call.method e.call.input = some e.answer ∧
      Messages.reply mode cfg.channelIO op e (s.1.route i) z := by
  obtain ⟨op,e,took,reply⟩ := (Messages.edge mode (proof.reached reached) next).reply site
  exact ⟨op,e,took,(Messages.issued h took).2.1,reply⟩

end Vive.Compiler.Service.Worker.Channel
