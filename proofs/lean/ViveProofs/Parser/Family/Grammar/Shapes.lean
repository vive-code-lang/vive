-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Keywords
import ViveProofs.Parser.Family.Grammar.Input
import ViveProofs.Parser.ValueShapes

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
def symbol := word ⋅ many (literal "." ⋅ ident)
def qualified (member : Rule) := symbol ⋅ literal ":" ⋅ literal ":" ⋅ member ⋅ many (literal "." ⋅ ident)
def indexKey := Rule.alt word (ref "code-number")
def selection := literal "[" ⋅ optional (literal "@") ⋅ indexKey ⋅ literal "]" ⋅ many (literal "." ⋅ ident)
def adjacentItems (item : Rule) := item ⋅ many item
def sequence (item : Rule) := item ⋅ many (literal "," ⋅ item)
def paren (items : Rule) := literal "(" ⋅ items ⋅ literal ")"
abbrev formal := ref "template-parameter"
abbrev fragmentToken := Rule.token "FRAGMENT-TOKEN"
abbrev inputPart := ref "fragment-part"
def brackets (l r : String) := literal l ⋅ many inputPart ⋅ literal r
def annotation := Rule.alt (literal ":" ⋅ ident) (literal "=" ⋅ ref "template-argument")
def head := ident ⋅ paren (optional (ref "template-names"))
abbrev item := ref "static-family-row"
abbrev actual := ref "template-argument"
def pack := literal "[" ⋅ optional (sequence item) ⋅ literal "]"
def arguments := paren (optional (sequence actual))
abbrev parameter := ref "family-parameter"
def braced := literal "{" ⋅ ident ⋅ literal "}"
def names := sequence parameter
def indexedParameters := parameter ⋅ literal "," ⋅ adjacentItems parameter
def localName := ref "fragment-local"
def locals := literal "local" ⋅ localName ⋅ many (optional (literal ",") ⋅ localName)
def definition (kind : Bool) :=
  if kind then optional (literal "asm") ⋅ literal "fragment" ⋅ ref "template-head" ⋅ optional locals
  else literal "family" ⋅ ref "template-head"
def templateUse := ident ⋅ ref "template-arguments"

def use (kind : Bool) := literal (Declared.invocation kind) ⋅ (if kind then ref "template-use" else templateUse)
def arithmeticMode := Rule.alt (literal "checked") (.alt (literal "wrapping") (literal "trap")) ⋅ optional (literal "ambient")
def familyPolicy := literal "defaults" ⋅ literal ".." ⋅ ident ⋅ ref "template-arguments" ⋅ .optional (ref "arithmetic-mode")
def definitionName (kind : Bool) := if kind then "fragment-header" else "family-header"
def useName (kind : Bool) := if kind then "fragment-call" else "family-instance"

def invocationName (kind short : Bool) := if short then "template-use" else useName kind

def hole := literal "{" ⋅ Rule.token "CORE-NAME" ⋅ literal "}"
def suffix := Rule.alt word (.alt (.token "INT") hole)
def templateName := optional word ⋅ hole ⋅ many suffix
def part := Rule.alt word (ref "family-name")
def parts := part ⋅ many (literal "." ⋅ ident)
def composedCode := parts ⋅ literal ":" ⋅ literal ":" ⋅ Rule.alt word (.alt (ref "family-name") (literal "*")) ⋅ many (literal "." ⋅ ident)

def values : Rules := [
  ("family-name", templateName), ("family-symbol", parts ⋅ many selection), ("family-symbol", composedCode),
  ("relative-code", literal ":" ⋅ literal ":" ⋅ word), ("code-value", word ⋅ ref "relative-code"),
  ("code-number", ref "code-value"), ("code-number", Rule.token "INT"),
  ("code-name", ident), ("code-name", ref "reserved-word"),
  ("family-symbol", symbol ⋅ many selection), ("family-symbol", qualified word), ("family-symbol", qualified (literal "*")),
  ("family-constant", ref "family-symbol"), ("family-constant", Rule.token "INT"),
  ("family-constant", Rule.token "FLOAT"), ("family-constant", Rule.token "BYTE-STRING")]

def named : Rules := ValueShapes.operators ++ [
  ("fragment-local", parameter), ("fragment-local", literal ".."), ("family-parameter", ident), ("family-parameter", braced),
  ("family-names", names), ("family-parameters", adjacentItems parameter), ("family-parameters", paren (ref "family-names")),
  ("family-parameters", indexedParameters),
  ("static-family-cell", cell), ("static-family-cell", ref "infix-op"),
  ("static-family-row", adjacentItems rowCell), ("static-family-row", paren (sequence rowCell)),
  ("template-argument", cell), ("template-argument", pack),
  ("template-parameter", parameter ⋅ optional annotation), ("template-names", sequence formal),
  ("template-head", head), ("template-head", ident ⋅ many formal),
  ("fragment-part", fragmentToken), ("fragment-part", brackets "(" ")"), ("fragment-part", brackets "[" "]"),
  ("fragment-part", brackets "{" "}"), ("fragment-input", adjacentItems inputPart), ("template-argument", ref "fragment-input"),
  ("template-arguments", arguments), ("template-arguments", many actual),
  (definitionName true, definition true), (definitionName false, definition false),
  ("arithmetic-mode", arithmeticMode), (useName false, familyPolicy),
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
