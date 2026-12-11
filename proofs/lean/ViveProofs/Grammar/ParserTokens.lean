-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations

/-! Relate the value and mixed module readers to their located token streams. -/
namespace ViveProofs.Grammar
open Vive.Surface

/-- For a successful value lexer the production parser consumes its exact
    token array. This also covers token arrays on which parsing fails. -/
theorem parser_uses_tokens (path : String) :
    ∃ parse : Array Token → Except String ParsedModule, ∀ text ts,
    lex path text 1 = .ok ts → parseModule path text = parse ts := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro text ts h
  unfold parseModule
  change ((match lex path text 1 with | .ok t => pure t | .error e => _) >>= _) = _
  rw [h]
  simp only [pure_bind]
  exact rfl

private theorem explicit_tokens (path : String) (file : Option String) :
    ∃ parse : Array Token → Except String (String × Frame.Pending), ∀ text,
      Frame.readModule path text file = (lexMixed path text 1 >>= parse) := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro text
  unfold Frame.readModule
  exact rfl

/-- Classification fixes which mixed parser runs. Its input is exactly
    the array from the production lexer, including the end marker. -/
theorem parts_use_tokens (path : String) (file : Option String) (role : ModuleRole) :
    ∃ parse : Bool → Array Token → Except String ModuleParts, ∀ text,
      readModuleParts path text file role =
        (lexMixed path text 1 >>= parse (Frame.explicitModule text)) := by
  obtain ⟨frame, h⟩ := explicit_tokens path file
  refine ⟨fun explicit => if explicit then ?_ else ?_, ?_⟩
  rotate_right
  intro text
  unfold readModuleParts
  cases classify : Frame.explicitModule text
  · simp only [classify, Bool.false_eq_true, ↓reduceIte, pure_bind, lexFrame]
    exact rfl
  · simp only [classify, ↓reduceIte, h, bind_assoc]
    exact rfl

end ViveProofs.Grammar
