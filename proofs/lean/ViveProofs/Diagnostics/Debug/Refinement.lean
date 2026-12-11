-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Edits
import ViveProofs.Diagnostics.Signatures.Origin

/-! Refining bank restores and parallel exits retains PC positions and the original explicit stop. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Refinement
open Optimizer

private abbrev State := MProd Bool (Array Instr)

private theorem updates {xs : List α} {edit : α → State → Result (ForInStep State)}
    (first : SourcePC code start.snd) (run : forIn xs start edit = .ok result)
    (safe : ∀ x s, SourcePC code s.snd → Result.Ensures (ControlFlow.Yields (fun t : State => SourcePC code t.snd)) (edit x s)) :
    SourcePC code result.snd := SourceRows.loop (fun t : State => SourcePC code t.snd) run first (fun x _ => safe x)

theorem refined (done : Calls.refine q possible fresh returns = .ok next) : SourcePC q.code (next.getD q).code := by
  unfold Calls.refine at done
  dsimp only at done
  split at done
  · cases done; exact .refl _
  simp only [pure_bind,Std.Range.forIn_eq_forIn_range'] at done
  obtain ⟨⟨changed,rows⟩,scan,done⟩ := Result.bind_ok done
  have kept := updates (.refl _) scan (by
    rintro pc ⟨flag,body⟩ prior
    unfold Result.Ensures
    intro s ran
    dsimp only at ran
    split at ran
    · rcases Signatures.selected ran with ran|ran <;> cases Except.ok.inj ran
      · exact prior.trans .jump
      · exact prior
    · obtain ⟨site,_,ran⟩ := Result.bind_ok ran
      rcases Signatures.selected ran with ran|ran
      · cases Except.ok.inj ran; exact prior
      obtain ⟨result,scan,ran⟩ := Result.bind_ok ran
      cases Except.ok.inj ran
      refine updates prior scan ?_
      rintro ⟨idx,left⟩ ⟨f,code⟩ earlier
      unfold Result.Ensures
      intro s set
      dsimp only at set
      split at set <;> try contradiction
      rcases Signatures.selected set with set|set <;> cases Except.ok.inj set
      · exact earlier.trans .step
      · exact earlier
    · cases Except.ok.inj ran; exact prior)
  split at done
  · obtain ⟨_,edit,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    exact (kept.trans (Edits.prunedCode edit)).trans (.allocated ..)
  · cases done; exact .refl _

end Refinement

end ViveProofs.Diagnostics.Debug
