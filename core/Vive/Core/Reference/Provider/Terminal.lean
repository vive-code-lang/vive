-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! Recover the last instruction of a complete provider execution
    as the end of a reachable prefix, including a fault raised inside
    a nested activation. -/
namespace Vive.Core.Reference.Provider

theorem Execution.terminal (run : Execution p policy oracle f stack m h result mem k)
    (start : Prefix p policy oracle root args initial origin f stack m h) :
    ∃ frame frames before host, Prefix p policy oracle root args initial origin frame frames before host ∧
      Step p policy oracle frame frames before host (.stop result mem) k := by
  induction run with
  | stop last => exact ⟨_,_,_,_,start,last⟩
  | next advance _ ih => exact ih (.next start advance)

theorem Step.fault_site (last : Step p policy oracle f stack m h (.stop (.fault why) mem) k) :
    f.proc.code[f.pc]? = some .fault := by
  cases last with
  | foreign call => cases call
  | ordinary raw =>
    have observed := InstructionStep.observed raw
    cases stack <;> cases observed <;> assumption

theorem Execution.fault_site (run : Execution p policy oracle (Machine.frame q args) [] m h (.fault why) mem k) :
    ∃ f stack before host, Prefix p policy oracle q args m h f stack before host ∧ f.proc.code[f.pc]? = some .fault := by
  obtain ⟨_,_,_,_,path,step⟩ := run.terminal .begin
  exact ⟨_,_,_,_,path,step.fault_site⟩

end Vive.Core.Reference.Provider
