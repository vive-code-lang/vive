-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module

/-! In an explicit frame module or a braced module with typed places, the
    parser receives the mixed lexer's full array of located tokens. The
    subsequent graph builder retains the original source text. -/
namespace ViveProofs.Grammar
open Vive Vive.Surface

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

private theorem source_after_frame (file : Option String) :
    ∃ lower : Frame.Pending → Except String Source.Module, ∀ text,
      Frame.isModule text → Source.parse text file =
        (Source.frameWithValues (file.getD "<source>") text file >>= fun r => lower r.2.1) := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro text classified
  simp only [Source.parse, classified, ↓reduceIte]
  change ((Source.frameWithValues (file.getD "<source>") text file >>= fun r => pure (r.1,r.2.1)) >>= _) = _
  simp only [bind_assoc, pure_bind, bind_pure]
  congr 1
  funext result
  generalize result.2.1 = pending
  exact rfl

/-- The frame graph retains the captured text in its root module and the
    parsed place declarations under the name used for lexical resolution. -/
def mixedGraph (path text : String) (parts : ModuleParts) : ModuleGraph :=
  let graph := ModuleGraph.single path text parts.values
  let pending := {parts.places with sourceModule := if parts.places.ordinary then some parts.values.name.text else none}
  {graph with frames := graph.frames.insert graph.root pending}

/-- The same parsed parts feed both the direct query and Source.parse.
    The parser sees only the located tokens and the explicit-frame bit.
    Source.parse then builds the captured graph and lowers its frame. -/
theorem mixed_parser_uses_tokens (file : Option String) :
    let path := file.getD "<source>"
    ∃ parse : Bool → Array Token → Except String ModuleParts,
    ∃ lower : Frame.Pending → Except String Source.Module, ∀ text,
      Frame.isModule text →
      let parts := lexMixed path text 1 >>= parse (Frame.explicitModule text)
      readModuleParts path text file = parts ∧
      Source.parse text file = (do
        let result ← parts
        let frame ← Source.frameGraph (mixedGraph path text result)
        lower frame.2.1) := by
  obtain ⟨parse, parsed⟩ := parts_use_tokens (file.getD "<source>") file .source
  obtain ⟨lower, lowered⟩ := source_after_frame file
  refine ⟨parse, lower, fun text classified => ⟨parsed text, ?_⟩⟩
  rw [lowered text classified, Source.frameWithValues, parsed, bind_assoc]
  exact rfl

end ViveProofs.Grammar
