-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Lists
import ViveProofs.Parser.Syntax

/-! Consecutive declaration items in source order. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor Parse peek)
open scoped Vive.Surface.Pass.Recursion

/-- Consecutive value reads, ending at the first token outside the section. -/
inductive Series (more : Cursor → Prop) (r : Cursor → α → Cursor → Prop) :
    Cursor → List α → Cursor → Prop
  | stop (no : ¬more s) : Series more r s [] s
  | next (go : more s) (first : r s x u) (rest : Series more r u xs t) : Series more r s (x :: xs) t

theorem Series.end_ (h : Series more r s xs t) : ¬more t := by induction h <;> assumption

theorem Series.span (h : Series more r s xs t)
    (valid : ∀ {s x t}, r s x t → Span s t) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ first _ ih => exact (valid first).trans ih

private def step (more : Token → Bool) (p : Parse α) (xs : Array α) : Parse (ForInStep (Array α)) := do
  if more (← peek) then return .yield (xs.push (← p))
  else return .done xs

private theorem steps_iff {p : Parse α} (item : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Steps (fun a => Reads (step more p a)) xs s ys t ↔
      ∃ tail, Series (fun s => more (token s)) r s tail t ∧ ys.toList = xs.toList ++ tail := by
  have done (a b s t) : Reads (step more p a) s (.done b) t ↔ ¬ more (token s) ∧ a = b ∧ s = t := by
    simp [step,reads_ite,and_assoc,exists_and_left]
  have next (a b s t) : Reads (step more p a) s (.yield b) t ↔
      more (token s) ∧ ∃ x, r s x t ∧ a.push x = b := by
    simp [step,reads_ite,item,and_assoc,exists_and_left]
  constructor
  · intro h
    induction h with
    | done stop =>
      obtain ⟨no,rfl,rfl⟩ := (done ..).mp stop
      exact ⟨[],.stop no,by simp⟩
    | more one _ ih =>
      obtain ⟨go,x,head,rfl⟩ := (next ..).mp one
      obtain ⟨tail,rest,eq⟩ := ih
      exact ⟨_,.next go head rest,by simpa using eq⟩
  · rintro ⟨_,h,eq⟩
    induction h generalizing xs with
    | stop no =>
      have same : xs = ys := by simpa using eq.symm
      exact .done ((done ..).mpr ⟨no,same,rfl⟩)
    | @next s x u tail t go head _ ih =>
      exact .more ((next ..).mpr ⟨go,x,head,rfl⟩) (ih (xs:=xs.push x) (by simpa using eq))

theorem manyWhile_iff {p : Parse α} (item : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (Vive.Surface.Parser.manyWhile more p) s xs t ↔ Series (fun s => more (token s)) r s xs.toList t := by
  change Reads (forIn Lean.Loop.mk #[] (fun _ => step more p) >>= pure) s xs t ↔ _
  rw [bind_pure,forIn_iff,steps_iff item]
  simp

end ViveProofs.Parser.Declarations
