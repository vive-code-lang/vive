-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration

namespace Vive.Core.Check.Elaboration

/-- All three target spellings enter the same argument elaborator.
    Recover the pair used by the common continuation. -/
theorem target_selected {f : String × List Ty → Result Builder} {site : Line} {spec : String}
    (ok : (match site.resolvedCall with
      | some [] => pure (spec,[]) >>= f
      | some ts => pure (spec.takeWhile (· != '<'),ts) >>= f
      | none => do
        let (name,spellings) ← nameArg spec
        pure (name, ← spellings.mapM (parseTy params)) >>= f) = .ok value) : ∃ a, f a = .ok value := by
  split at ok
  case' h_3 =>
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  all_goals
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    exact ⟨_,ok⟩

end Vive.Core.Check.Elaboration
