-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Syntax
import ViveProofs.Parser.Type

/-! From actual qualified names and types to the named EBNF productions.
The schema lists the forms the value reader needs. The grammar can admit
additional alternatives. -/
namespace ViveProofs.Parser

open Vive.Surface (Cursor)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref many)
local infixr:60 " ⋅ " => Rule.seq

private def field := literal "." ⋅ Rule.token "IDENT"
private def pathShape := Rule.token "IDENT" ⋅ many field
private def hostShape := literal "host" ⋅ ref "path"
private def resultShape := ref "path" ⋅ literal "[" ⋅ ref "type" ⋅ literal "," ⋅ ref "type" ⋅ literal "]"

def typeShapes : Rules := [
  ("path", pathShape), ("type", ref "path"), ("type", hostShape), ("type", resultShape)]

theorem Fields.grammar (h : Fields s xs t) (plain : PlainNames s) :
    Syntax g (many (literal "." ⋅ Rule.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih =>
    exact ((Syntax.literal dot).seq (Syntax.ident (plain.advance _ name))).more (ih plain.advance.advance)

theorem Path.grammar (h : Path s n t) (forms : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (ref "path") s t := by
  obtain ⟨name,_,fields,_⟩ := h
  exact ((Syntax.ident (plain _ name)).seq (fields.grammar plain.advance)).grant
    (forms "path" pathShape (by simp [typeShapes]))

private theorem Path.typing (h : Path s n t) (forms : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (ref "type") s t :=
  (h.grammar forms plain).grant (forms "type" (ref "path") (by simp [typeShapes]))

theorem TypeForm.grammar (h : TypeForm s ty t) (forms : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (ref "type") s t := by
  cases h with
  | named _ path _ => exact path.typing forms plain
  | host kw path _ =>
    exact ((Syntax.literal kw.1).seq (path.grammar forms plain.advance)).grant
      (forms "type" hostShape (by simp [typeShapes]))
  | result _ path _ bracket ok comma err close =>
    have before := (plain.span path.span.1).advance
    have failure := (before.span ok.span.1).advance
    have shape : Syntax g resultShape s _ :=
      (path.grammar forms plain).seq ((Syntax.literal bracket).seq ((ok.typing forms before).seq
        ((Syntax.literal comma).seq ((err.typing forms failure).seq (Syntax.literal close)))))
    exact shape.grant (forms "type" resultShape (by simp [typeShapes]))

theorem reference_syntax (read : Reads Vive.Surface.reference s n t)
    (forms : Supplies g typeShapes) (plain : PlainNames s) : Syntax g (ref "path") s t :=
  (reference_iff.mp read).grammar forms plain

theorem typeRef_syntax (read : Reads Vive.Surface.typeRef s ty t)
    (forms : Supplies g typeShapes) (plain : PlainNames s) : Syntax g (ref "type") s t :=
  (typeRef_iff.mp read).grammar forms plain

end ViveProofs.Parser
