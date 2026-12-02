-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Execution

namespace Vive.Core.Reference.Provider

/-- Every finite prefix is observable, including one before a fault,
    a blocked provider or a nonterminating call. -/
inductive Prefix (p : Checked) (policy : RunPolicy) (oracle : Oracle σ)
    (root : CheckedProc) (args : Slots) (m : Memory) (initial : σ) :
    Machine.Frame → List Machine.Continuation → Memory → σ → Prop where
  | begin : Prefix p policy oracle root args m initial (Machine.frame root args) [] m initial
  | next (prior : Prefix p policy oracle root args m initial f stack mem state)
      (step : Step p policy oracle f stack mem state (.next g rest after) final) :
      Prefix p policy oracle root args m initial g rest after final

theorem Prefix.current (run : Prefix p policy oracle root args m initial f stack mem state)
    (supplied : Supplies p oracle grant) : Current p policy grant root (entrySlots root args) f stack := by
  induction run with
  | begin => exact ⟨_,.root,.entry⟩
  | next _ step ih => exact step.valid supplied ih

end Vive.Core.Reference.Provider
