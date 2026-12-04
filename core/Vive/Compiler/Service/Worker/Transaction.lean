-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Trace
import Vive.Compiler.Service.Worker.Schedules.Inspect
import Vive.Compiler.Service.Worker.Verify

/-!
# Certifying transaction histories in the actual worker C

Find a single holder in every reached parallel scope. Reconstruct
the application count and receipt from the raw header calls for
every configuration, startup result and interleaving.
-/
namespace Vive.Compiler.Service.Worker.Transaction

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling
open Runtime.Service (RunOptions)

structure Certificate (c : Product p trusted opts) (m : Backend := backend c.unit)
    extends Wrapper.Image c.unit c.workers m.observe where
  history : Schedules.Inspected m.defs body (Transactions.monitor m.defs)

def certify (c : Product p trusted opts) (m : Backend := backend c.unit) : Core.Result (Certificate c m) := do
  let main ← Wrapper.read c.unit c.workers m.observe
  let some ok := Schedules.inspect m.defs main.body (Transactions.monitor m.defs) Worker.fuel
    | throw "could not establish the single transaction holder and receipt"
  return ⟨main,ok.down⟩

def collect (c : Product p trusted opts) (m : Backend) : Option (Certificate c m) := do
  guard (!(Transactions.users m.defs).isEmpty)
  (certify c m).toOption

variable {c : Product p trusted opts} {m : Backend}

theorem Certificate.records (proof : Certificate c m) (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run m.defs cfg proof.body pick n = some t ∧ Transactions.Recorded m.defs proof.body.input cfg pick n es t := by
  obtain ⟨_,ready⟩ := proof.history cfg
  exact Transactions.records ready pick n

theorem Certificate.header {header : String} (proof : Certificate c m) (h : C.Service.Runtime.Transaction.Certificate header true)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run m.defs cfg proof.body pick n = some t ∧ Transactions.Recorded m.defs proof.body.input cfg pick n es t ∧
      Transactions.readback header true cfg es = some (Transactions.view t.2) ∧
      Transactions.printed header cfg es = some ⟨Transactions.applied es cfg,(es.filterMap Transactions.Mark.receipt).map (17,·)⟩ ∧
      Transactions.applied es cfg ≤ 1 ∧ (es.filterMap Transactions.Mark.receipt).length ≤ 1 := by
  obtain ⟨es,t,ran,trace⟩ := proof.records cfg pick n
  have keep := trace
  obtain ⟨_,_,_,log⟩ := trace
  exact ⟨es,t,ran,keep,log.globals h,log.report h,log.once⟩

end Vive.Compiler.Service.Worker.Transaction
