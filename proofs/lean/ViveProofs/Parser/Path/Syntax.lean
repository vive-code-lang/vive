-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Syntax
import ViveProofs.Parser.Path

/-! A declaration reference uses one source label per path component. -/
namespace ViveProofs.Parser
open Grammar (Rule)
open Grammar.Rule (literal many)
local infixr:60 " ⋅ " => Rule.seq

theorem DeclaredFields.grammar (h : DeclaredFields s xs t) :
    Syntax g (many (literal "." ⋅ Rule.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih => exact ((Syntax.literal dot).seq (Syntax.ident name)).more ih

/-- Authored tokens carry their own spelling. A substituted token may
    carry a local place identity and its declaration spelling separately. -/
def LabelStream (tokens : Array Vive.Surface.Token) :=
  ∀ s : Vive.Surface.Cursor, s.tokens = tokens → CatalogLabel s →
    Grammar.Lexical.vocabulary.token "CORE-NAME" (token s)

theorem CatalogFields.grammar (h : CatalogFields s xs t) (source : LabelStream s.tokens) :
    Syntax g (many (literal "." ⋅ Rule.token "CORE-NAME")) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih => exact ((Syntax.literal dot).seq (Syntax.lexical (source _ rfl name))).more (ih source)

theorem Path.grammar (h : Path s n t) (source : LabelStream s.tokens) :
    Syntax g (Rule.token "CORE-NAME" ⋅ many (literal "." ⋅ Rule.token "CORE-NAME")) s t :=
  let ⟨name,_,fields,_⟩ := h
  (Syntax.lexical (source _ rfl name)).seq (CatalogFields.grammar fields source)

theorem reference_syntax (read : Reads Vive.Surface.reference s n t) (source : LabelStream s.tokens) :
    Syntax g (Rule.token "CORE-NAME" ⋅ many (literal "." ⋅ Rule.token "CORE-NAME")) s t :=
  (reference_iff.mp read).grammar source

end ViveProofs.Parser
