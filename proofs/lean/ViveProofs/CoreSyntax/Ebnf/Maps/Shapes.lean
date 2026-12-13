-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! The paired storage grammar names the members of a layout set,
    the operand forms that bind or reuse its tags, and the optional
    traversal and context of a map header. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Grammar (Rule)
open Grammar.Rule (literal token ref many alt optional)
local infixr:60 " ⋅ " => Rule.seq

abbrev id_ := token "NAME"
abbrev tpl := token "LAYOUT-NAME"
abbrev nl := token "NL"
abbrev layout := ref "byte-layout"
abbrev item := ref "layout-entry"
abbrev use_ := ref "layout-use"

abbrev element := id_ ⋅ literal ":" ⋅ layout
abbrev operand := alt layout (alt id_ (id_ ⋅ literal ":" ⋅ id_))
abbrev layouts := literal "layouts" ⋅ id_ ⋅ item ⋅ many item ⋅ nl
abbrev pair := alt (use_ ⋅ use_) (literal "inplace" ⋅ use_)
abbrev public_ := Rule.optional (literal "pub")
abbrev reverse_ := Rule.optional (literal "reverse")
abbrev capture := Rule.optional (literal "with" ⋅ alt (literal "word") (literal "bytes"))
abbrev request := tpl ⋅ reverse_ ⋅ pair ⋅ id_ ⋅ capture ⋅ MethodRules.authority ⋅ nl
abbrev header := public_ ⋅ literal "map" ⋅ request

def shapes : Grammar.Rules :=
  [("layout-entry",element),("layout-use",operand),("storage-layouts",layouts),("storage-map",header)]

abbrev Forms := Grammar.Retains shapes

structure Rules (g : Grammar.Rules) : Prop where
  forms : Forms g
  bytes : ByteRules g

end ViveProofs.CoreSyntax.Ebnf.Maps
