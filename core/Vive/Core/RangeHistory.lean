import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory

namespace Vive.Core.Range
open Reference

theorem cmp_values (raw : runOp policy s m (.cmp cmp a b) = .ok out) :
    out.slots = s ∧ ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ out.ok = cmp.eval x y := by
  obtain ⟨x,left,more⟩ := Result.bind_ok raw
  obtain ⟨y,right,done⟩ := Result.bind_ok more
  cases done
  exact ⟨rfl,x,y,left,right,rfl⟩

theorem history_visit (h : History prog policy proc start pc s) :
    Analysis.Visit (Reference.RawStep proc policy) start pc s := by
  induction h with
  | entry => exact .entry
  | jump _ atPC ih => exact .next ih (.jump atPC)
  | op _ atPC raw ih => exact .next ih (.op atPC raw)
  | windowRefused _ atPC _ ih => exact .next ih (.windowRefused atPC)
  | call _ atPC _ _ _ _ ih _ => exact .next ih (.call atPC _ _)

end Vive.Core.Range
