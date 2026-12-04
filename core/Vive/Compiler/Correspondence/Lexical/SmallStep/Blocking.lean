-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Safety
import Vive.Compiler.Correspondence.Lexical.SmallStep.Observe

/-! An invocation can block when some finite transition sequence
    reaches an unfinished command with no successor. In a safe
    continuation that command is an unanswered request. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def Stalls (send : Dispatch ι ω) (c : Code ι α) (s : ω) := ∃ d z, Path send c s d z ∧ ¬Live send d z

theorem unstalled : ¬Stalls send c s ↔ Progress send c s := by simp [Stalls,Progress]

theorem Endless.live (h : Endless send c s) : Live send c s := by
  obtain ⟨⟨d,t⟩,step,_⟩ := Vive.Analysis.Infinite.tail h
  exact .inr ⟨d,t,step⟩

theorem Endless.unstalled (fixed : Functional send) (h : Endless send c w) : ¬Stalls send c w := by
  rintro ⟨_,_,path,no⟩
  exact no (Endless.live (Path.endless fixed path h))

theorem Endless.iff (fixed : Functional send) :
    Endless send c w ↔ (¬∃ v z, Finite send c w v z) ∧ ¬Stalls send c w :=
  ⟨fun h => ⟨h.unfinished fixed,h.unstalled fixed⟩,fun ⟨finite,ready⟩ => Progress.endless (SmallStep.unstalled.mp ready) finite⟩

def Disabled (send : Dispatch ι ω) : Watch ι ω := fun i n args s => ¬∃ code z, send i n args s code z

theorem Current.unavailable {send : Dispatch ι ω}
    (lacks : ∀ {env n args w}, watch env n args w → Disabled send env n args w)
    (mark : Current watch c s) : ¬Live send c s := by
  induction mark with
  | request now =>
    rintro (⟨_,bad⟩|⟨_,_,step⟩)
    · cases bad
    · cases step with | request open_ => exact lacks now ⟨_,_,open_⟩
  | enter here ih =>
    rintro (⟨_,bad⟩|⟨_,_,step⟩)
    · cases bad
    · cases step with
      | resume => cases here
      | enter next => exact ih (.inr ⟨_,_,next⟩)

theorem Safe.unavailable {send : Dispatch ι ω}
    (identified : ∀ {i n args s}, permit i n args → Disabled send i n args s → watch i n args s)
    (safe : Safe permit reply c s) (no : ¬Live send c s) : Current watch c s := by
  induction safe with
  | done => exact (no (.inl ⟨_,rfl⟩)).elim
  | request ok _ _ =>
    apply Current.request
    apply identified ok
    rintro ⟨_,_,take⟩
    exact no (.inr ⟨_,_,.request take⟩)
  | seq _ _ ih _ =>
    apply Current.enter
    apply ih
    rintro (⟨_,rfl⟩|⟨_,_,step⟩)
    · exact no (.inr ⟨_,_,.resume⟩)
    · exact no (.inr ⟨_,_,.enter step⟩)
  | loop => exact (no (.inr ⟨_,_,.loop⟩)).elim

theorem Safe.admitted (h : Current watch c s) (ok : Safe permit reply c s) :
    ∃ i n args, permit i n args ∧ watch i n args s := by
  induction h with
  | request seen =>
    cases ok with
    | request can _ => exact ⟨_,_,_,can,seen⟩
  | enter _ ih =>
    cases ok with
    | seq first _ => exact ih first

end SmallStep

end Vive.Compiler.Correspondence.Lexical
