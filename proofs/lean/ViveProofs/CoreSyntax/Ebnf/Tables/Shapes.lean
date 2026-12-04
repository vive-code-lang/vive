-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure
import ViveProofs.CoreSyntax.Ebnf.Storage

/-! Exact shapes of the literal table block in the maintained Core
    storage grammar. The count and width of its decoded values are
    additional conditions imposed by the declaration reader. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar (Rule)
open Grammar.Rule (literal token ref many alt)
local infixr:60 " ⋅ " => Rule.seq

abbrev nl := token "NL"
abbrev entry := alt (token "WORD-LITERAL") (alt (token "BE-QUOTED-BYTES") (token "QUOTED-BYTES"))
abbrev word_ := ref "table-entry"
abbrev row := word_ ⋅ many word_ ⋅ nl
abbrev body := nl ⋅ many (ref "table-row") ⋅ literal "end" ⋅ nl
abbrev widths := ref "table-width"
abbrev extra := literal "offsets" ⋅ token "NAME" ⋅ widths
abbrev header := Rule.optional (literal "private") ⋅ literal "table" ⋅ token "NAME" ⋅ widths ⋅ Rule.optional extra
abbrev table := ref "table-header" ⋅ body

def shapes : Grammar.Rules := [("table-entry",entry),("table-row",row),("table-header",header),("storage-table",table)]

abbrev Forms := Grammar.Retains shapes

structure Rules (g : Grammar.Rules) : Prop where
  forms : Forms g
  width : Storage g

end ViveProofs.CoreSyntax.Ebnf.Tables
