-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Trace
import Vive.Compiler.Service.Worker.Schedules.Inspect
import Vive.Compiler.Service.Launch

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

abbrev Certificate (defs : Definitions) (main : C.Service.Wrapper) :=
  Schedules.Inspected defs main (Transactions.monitor defs)

def collect (defs : Definitions) (main : C.Service.Wrapper) : Option (PLift (Certificate defs main)) := do
  guard (!(Transactions.users defs).isEmpty)
  Schedules.inspect defs main (Transactions.monitor defs) Worker.fuel

variable {defs : Definitions} {main : C.Service.Wrapper}

theorem Certificate.records (proof : Certificate defs main) (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Transactions.Recorded defs main.input cfg pick n es t :=
  Transactions.records (proof cfg).choose_spec pick n

theorem Certificate.header {header : String} (proof : Certificate defs main) (h : C.Service.Runtime.Transaction.Certificate header true)
    (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Transactions.Recorded defs main.input cfg pick n es t ∧
      Transactions.readback header true cfg es = some (Transactions.view t.2) ∧
      Transactions.printed header cfg es = some ⟨Transactions.applied es cfg,(es.filterMap Transactions.Mark.receipt).map (17,·)⟩ ∧
      Transactions.applied es cfg ≤ 1 ∧ (es.filterMap Transactions.Mark.receipt).length ≤ 1 := by
  obtain ⟨es,t,ran,trace⟩ := proof.records cfg pick n
  have keep := trace
  obtain ⟨_,_,_,log⟩ := trace
  exact ⟨es,t,ran,keep,log.globals h,log.report h,log.once⟩

end Vive.Compiler.Service.Worker.Transaction
