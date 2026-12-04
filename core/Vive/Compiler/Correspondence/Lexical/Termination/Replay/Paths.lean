-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Calls
import Vive.Compiler.Correspondence.Lexical.SmallStep.Observe

/-! Every prefix of a certified pure path has the same verdict.
    It either finishes or has a local successor. Thus a pure
    witness excludes blocking and external requests even under
    a partial, nondeterministic oracle. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
variable {local_ : Dispatch ι Unit} {send : Dispatch ι ω}

theorem Is.next (ok : Is local_ c a) :
    (∃ v, c = .done v) ∨ ∃ d, Tick local_ c () d () ∧ Is local_ d a := by
  cases a with
  | result x =>
    cases ok with
    | refl => exact .inl ⟨_,rfl⟩
    | cons head tail => exact .inr ⟨_,head,tail⟩
  | infinite =>
    obtain ⟨⟨d,_⟩,step,rest⟩ := Analysis.Infinite.tail ok
    exact .inr ⟨d,step,rest⟩

theorem Is.at (h : Isolates local_ send) (ok : Is local_ c a) (way : Path send c w d z) : Is local_ d a := by
  induction way with
  | refl => exact ok
  | cons head _ ih =>
    rcases ok.next with ⟨_,rfl⟩|⟨_,step,tail⟩
    · cases head
    obtain ⟨rfl,_⟩ := (forced h step _ _ _).mp head
    exact ih tail

theorem Is.live (h : Isolates local_ send) (ok : Is local_ c a) : Progress send c w := by
  intro d z path
  rcases (ok.at h path).next with done|⟨t,go,_⟩
  · exact .inl done
  exact .inr ⟨t,z,(forced h go z _ _).mpr ⟨rfl,rfl⟩⟩

def Silent (watch : Watch Activation ω) := ∀ env name loans args w, ¬watch env (.procedure name loans) args w

private theorem unheard (silent : Silent watch) (issued : direct p env req args () next ()) : ¬watch env req args m := by
  obtain ⟨_,_,sent,_⟩ := issued
  cases req <;> try contradiction
  exact silent _ _ _ _ _

private theorem hidden (silent : Silent watch) (move : Tick (direct p) c a d b) (seen : Current watch c m) : False := by
  induction move with
  | request h =>
    cases seen with
    | request yes => exact unheard silent h yes
  | enter _ ih => cases seen; exact ih (by assumption)
  | resume => cases seen with | enter bad => cases bad
  | loop => cases seen

theorem Is.quiet {send : Dispatch Activation ω} (h : Isolates (direct p) send) (ok : Is (direct p) c a) (silent : Silent watch) :
    ¬SmallStep.Visible send watch c w := by
  rintro ⟨d,z,path,seen⟩
  rcases (ok.at h path).next with ⟨_,rfl⟩|⟨t,go,_⟩
  · cases seen
  exact hidden silent go seen

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
