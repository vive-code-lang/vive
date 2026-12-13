-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Syntax
import ViveProofs.Parser.Path

/-! A declaration path has an unreserved root and unreserved fields. -/
namespace ViveProofs.Parser
open Grammar (Rule)
open Grammar.Rule (literal many)
local infixr:60 " ⋅ " => Rule.seq

theorem DeclaredFields.grammar (h : DeclaredFields s xs t) :
    Syntax g (many (literal "." ⋅ Rule.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih => exact ((Syntax.literal dot).seq (Syntax.ident name)).more ih

theorem Path.grammar (h : Path s n t) :
    Syntax g (Rule.token "IDENT" ⋅ many (literal "." ⋅ Rule.token "IDENT")) s t :=
  let ⟨name,_,fields,_⟩ := h
  (Syntax.ident name).seq fields.grammar

theorem reference_syntax (read : Reads Vive.Surface.reference s n t) :
    Syntax g (Rule.token "IDENT" ⋅ many (literal "." ⋅ Rule.token "IDENT")) s t :=
  (reference_iff.mp read).grammar

end ViveProofs.Parser
