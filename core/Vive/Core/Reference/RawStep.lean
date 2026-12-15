-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceHistory
import Vive.Core.CallFrame.Outcomes

namespace Vive.Core.Reference.RawStep

/-- Each raw transition follows a feasible edge tagged with its source position. -/
theorem arrival (step : RawStep p policy pc s dst t) :
    ∃ ins, p.code[pc]? = some ins ∧ (dst,pc) ∈ CallFrame.outcomes (some ins) pc (fun _ _ => pc) := by
  cases step with
  | jump site => exact ⟨_,site,by simp [CallFrame.outcomes]⟩
  | op site run => exact ⟨_,site,CallFrame.outcome rfl (CallFrame.ordinary run)⟩
  | scheduled site event => exact ⟨_,site,CallFrame.outcome rfl (CallFrame.scheduled event)⟩
  | denied site why => exact ⟨_,site,CallFrame.outcome (ok := false) rfl (.inr (CallFrame.denied why))⟩
  | windowRefused site => exact ⟨_,site,CallFrame.outcome (ok := false) rfl (.inr rfl)⟩
  | call site ok _ => exact ⟨_,site,CallFrame.outcome (ok := ok) rfl (.inr rfl)⟩

/-- Operations with call, provider or allocation outcomes in addition to a primitive step. -/
def external : Op → Bool
  | .call .. | .alloc .. | .fromWords .. | .reserve .. | .joinStart | .protocol _ | .choice | .bank .. => true
  | _ => false

theorem localOp {op : Op} (step : RawStep p policy pc s dst t) (site : p.code[pc]? = some (.step op yes no))
    (ordinary : external op = false) :
    ∃ m out, runOp policy s m op = .ok out ∧ out.slots = t ∧ (if out.ok then yes else no) = dst := by
  cases step with
  | jump atPC => simp [site] at atPC
  | op atPC raw =>
    cases Option.some.inj (site.symm.trans atPC)
    exact ⟨_,_,raw,rfl,rfl⟩
  | scheduled atPC why | denied atPC why =>
    cases Option.some.inj (site.symm.trans atPC)
    cases why <;> contradiction
  | windowRefused atPC | call atPC _ _ =>
    cases Option.some.inj (site.symm.trans atPC)
    contradiction

theorem binary (step : RawStep p policy pc s dst t) (site : p.code[pc]? = some (.step (.bin fn i x y) yes no)) :
    ∃ a b, readArg s x = .ok a ∧ readArg s y = .ok b ∧ t = s.set! i (some (.word (fn.eval a b))) := by
  obtain ⟨_,_,raw,rfl,_⟩ := step.localOp site rfl
  obtain ⟨_,left,ran⟩ := Result.bind_ok raw
  obtain ⟨_,right,done⟩ := Result.bind_ok ran
  cases done
  exact ⟨_,_,left,right,rfl⟩

end Vive.Core.Reference.RawStep
