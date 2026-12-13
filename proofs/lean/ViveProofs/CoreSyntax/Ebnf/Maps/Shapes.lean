-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! Concrete byte-map grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Grammar (Rule)
open Grammar.Rule (literal token ref many alt optional)
local infixr:60 " ⋅ " => Rule.seq

abbrev id_ := token "SYMBOL"
abbrev nl := token "NL"
abbrev layout := ref "byte-layout"
abbrev pair := alt (layout ⋅ layout) (literal "inplace" ⋅ layout)
abbrev public_ := Rule.optional (literal "pub")
abbrev reverse_ := Rule.optional (literal "reverse")
abbrev capture := Rule.optional (literal "with" ⋅ alt (literal "word") (literal "bytes"))
abbrev request := id_ ⋅ reverse_ ⋅ pair ⋅ alt id_ (token "MODULE") ⋅ capture ⋅ MethodRules.authority ⋅ nl
abbrev header := public_ ⋅ literal "map" ⋅ request

def shapes : Grammar.Rules := [("storage-map",header)]

abbrev Forms := Grammar.Retains shapes

structure Rules (g : Grammar.Rules) : Prop where
  forms : Forms g
  bytes : ByteRules g

end ViveProofs.CoreSyntax.Ebnf.Maps
