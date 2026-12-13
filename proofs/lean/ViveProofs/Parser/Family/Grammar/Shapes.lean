-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Keywords
import ViveProofs.Parser.Family.Grammar.Input
import ViveProofs.Parser.ValueShapes
import ViveProofs.Surface.Intrinsic

/-! EBNF forms needed by the definition and application readers.
    Schema inclusion and the reserved-word table can be established
    once for an edition of the grammar. -/
namespace ViveProofs.Parser.Family
open Grammar (Rule Rules Supplies DeclaredKeywords)
open Grammar.Rule (ref many literal optional)
local infixr:60 " ⋅ " => Rule.seq

namespace Form

abbrev ident := Rule.token "IDENT"
abbrev word := ref "code-name"
abbrev cell := ref "family-constant"
abbrev rowCell := ref "static-family-cell"
abbrev coreName := Rule.token "CORE-NAME"
def catalogPath := coreName ⋅ many (literal "." ⋅ coreName)
def symbol := word ⋅ many (literal "." ⋅ ident)
def root := Rule.token "CORE-NAME" ⋅ many (literal "." ⋅ ident)
def qualified (member : Rule) := root ⋅ literal "::" ⋅ member ⋅ many (literal "." ⋅ ident)
def indexKey := Rule.alt word (ref "code-number")
def selection := literal "[" ⋅ optional (literal "@") ⋅ indexKey ⋅ literal "]" ⋅ many (literal "." ⋅ ident)
def adjacentItems (item : Rule) := item ⋅ many item
def sequence (item : Rule) := item ⋅ many (literal "," ⋅ item)
def paren (items : Rule) := literal "(" ⋅ items ⋅ literal ")"
abbrev formal := ref "template-parameter"
abbrev fragmentToken := Rule.token "FRAGMENT-TOKEN"
abbrev inputPart := ref "fragment-part"
def brackets (l r : String) := literal l ⋅ many inputPart ⋅ literal r
def mode := Rule.alt (literal "place") (literal "static")
def annotation := literal ":" ⋅ ref "fragment-input"
def fallback := literal "=" ⋅ ref "template-argument"
def head := ident ⋅ paren (optional (ref "template-names"))
abbrev actual := ref "template-argument"
def arguments := paren (optional (sequence actual))
abbrev parameter := ref "family-parameter"
abbrev templateKey := ref "template-key"
def parameterForm := Rule.alt (literal "syntax" ⋅ parameter)
  (Rule.alt (optional mode ⋅ templateKey) (templateKey ⋅ annotation))
def braced := literal "{" ⋅ ident ⋅ literal "}"
def names := sequence parameter
def indexedParameters := parameter ⋅ literal "," ⋅ adjacentItems parameter
def locals := literal "local" ⋅ parameter ⋅ many (optional (literal ",") ⋅ parameter)
def bareDefinition (kind : Bool) :=
  if kind then optional (literal "asm") ⋅ literal "fragment" ⋅ ref "template-head" ⋅ optional locals
  else literal "family" ⋅ ref "template-head"
def definition (kind : Bool) := optional (literal "pub") ⋅ bareDefinition kind
def templateUse := ident ⋅ many (literal "." ⋅ ident) ⋅ ref "template-arguments"

def use (kind : Bool) := literal (Declared.invocation kind) ⋅ ref "template-use"
def definitionName (kind : Bool) := if kind then "fragment-header" else "family-header"
def useName (kind : Bool) := if kind then "fragment-call" else "family-instance"

def values : Rules := [
  ("code-selector", literal "::" ⋅ coreName), ("catalog-name", ref "place-path"), ("place-path", catalogPath),
  ("code-value", ref "catalog-name" ⋅ ref "code-selector"),
  ("code-number", ref "code-value"), ("code-number", Rule.token "INT"),
  ("code-name", ident), ("code-name", ref "reserved-word"),
  ("family-symbol", root ⋅ many selection), ("family-symbol", qualified word), ("family-symbol", qualified (literal "*")),
  ("family-constant", ref "family-symbol"), ("family-constant", Rule.token "INT"),
  ("family-constant", Rule.token "FLOAT"), ("family-constant", Rule.token "BYTE-STRING")]

abbrev rowNumber := ref "static-family-number"
abbrev primitive := Rule.alt (literal "word") (ref "integer-type")
def numbers : Rules := [
  ("static-family-cell", rowNumber), ("static-family-cell", paren rowNumber),
  ("static-family-number", literal "-" ⋅ Rule.token "INT"),
  ("static-family-number", primitive ⋅ paren (ref "signed-integer")),
  ("signed-integer", optional (literal "-") ⋅ Rule.token "INT")] ++
  ViveProofs.Surface.Intrinsic.widths.map fun name => ("integer-type", literal name)

def named : Rules := ValueShapes.operators ++ numbers ++ [
  ("family-parameter", ident), ("family-parameter", braced),
  ("family-names", names), ("family-parameters", adjacentItems parameter), ("family-parameters", paren (ref "family-names")),
  ("family-parameters", indexedParameters),
  ("static-family-cell", cell), ("static-family-cell", ref "infix-op"),
  ("static-family-row", adjacentItems rowCell), ("static-family-row", paren (sequence rowCell)),
  ("template-key", braced), ("template-key", Rule.token "CORE-NAME"),
  ("template-parameter", parameterForm ⋅ optional fallback), ("template-names", sequence formal),
  ("template-head", head), ("template-head", ident ⋅ many formal),
  ("fragment-part", fragmentToken), ("fragment-part", brackets "(" ")"), ("fragment-part", brackets "[" "]"),
  ("fragment-part", brackets "{" "}"), ("fragment-input", adjacentItems inputPart), ("template-argument", ref "fragment-input"),
  ("template-arguments", arguments), ("template-arguments", many actual),
  (definitionName true, definition true), (definitionName false, definition false),
  (useName true, use true), ("template-use", templateUse), (useName false, use false)]

structure Schema (g : Rules) : Prop where
  keywords : DeclaredKeywords g
  cells : Supplies g values
  forms : Supplies g named

def schema (g : Rules) : Except String (PLift (Schema g)) := do
  let cells ← Grammar.supply g values
  let forms ← Grammar.supply g named
  if keywords : DeclaredKeywords g then return ⟨keywords,cells.down,forms.down⟩
  throw "invalid reserved words for family symbols"

end Form

end ViveProofs.Parser.Family
