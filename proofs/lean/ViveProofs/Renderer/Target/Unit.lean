-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Unit
import ViveProofs.Renderer.Target.Preprocessing

/-! The verified tree reduction yields the same translation unit as
    interpreting its directives under the compiler's active macros. -/
namespace ViveProofs.Renderer.Target
open Vive.C.Scalar.Preprocessor

theorem selected (h : select fast text = some code) : interpret fast text = some code := by
  cases sw : switches text
  · simpa [select,interpret,sw] using h
  cases found : Vive.C.Scalar.Lexer.functionSource text with
  | none => simp [select,sw,found] at h
  | some raw =>
    cases got : read (Vive.Source.Rows.fields raw).toList with
    | none => simp [select,sw,found,got] at h
    | some tree =>
      have run := evaluates (fast := fast) tree.val
      rw [tree.property] at run
      simp [select,sw,found,got] at h
      simp [interpret,Vive.C.Scalar.Header.activeText,Vive.C.Scalar.Header.activeLines,sw,found,run,h]

private theorem many (texts : List String) (h : texts.mapM (select fast) = some out) :
    texts.mapM (interpret fast) = some out := by
  induction texts generalizing out with
  | nil => exact h
  | cons text xs ih =>
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨s,hit,rest⟩ := Option.bind_eq_some.mp h
    obtain ⟨ys,all,done⟩ := Option.bind_eq_some.mp rest
    cases done
    simp [selected hit,ih all]

theorem active_unit (flags : speed macros = fast) (checked : specialize fast original = some u) :
    active macros original = some u := by
  obtain ⟨defs,hit,done⟩ := Option.bind_eq_some.mp checked
  cases done
  simp [active,compile,flags,many _ hit]

end ViveProofs.Renderer.Target
