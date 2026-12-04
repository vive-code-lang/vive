-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! A typed procedure has a physical header, leading declarations,
    labeled statements, and one closing row. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Grammar (Rule Rules)
open Grammar.Rule (literal token ref many alt)
local infixr:60 " ⋅ " => Rule.seq

abbrev nl := token "NL"
abbrev label := token "NAME" ⋅ literal ":"
abbrev op := ref "storage-instruction"
abbrev tail_ := Rule.optional (ref "edges")
abbrev primitive := ref "storage-value" ⋅ tail_
abbrev instruction := alt (ref "instruction") (alt (ref "storage-call") (alt (literal "fault") primitive))
abbrev row := Rule.optional label ⋅ Rule.optional op ⋅ nl

abbrev visible := Rule.optional (alt (literal "private") (literal "policy"))
abbrev first := literal "proc" ⋅ ref "storage-header"
abbrev header := visible ⋅ first
abbrev head_ := ref "storage-proc-header"
abbrev locals := literal "locals" ⋅ token "TYPED-SLOTS" ⋅ nl
abbrev tabulate := literal "tabulate" ⋅ ref "table-width" ⋅ token "NAT" ⋅ nl
abbrev stage := literal "stage" ⋅ literal "results" ⋅ nl
abbrev directive := alt locals (alt tabulate stage)
abbrev directives := many (ref "storage-directive")
abbrev lines := many (ref "storage-line")
abbrev destination := Rule.optional (literal "->" ⋅ token "NAME")
abbrev valueBody := destination ⋅ token "S0-BLOCK"
abbrev frameBody := literal "frame" ⋅ token "S0-FRAME-BLOCK"
abbrev embedding := literal "surface" ⋅ alt valueBody frameBody ⋅ nl
abbrev body := alt (directives ⋅ lines) (ref "storage-embedded")
abbrev close := literal "end" ⋅ nl
abbrev block := head_ ⋅ ref "storage-body" ⋅ close

def shapes : Rules := [("storage-proc-header",header),("storage-instruction",instruction),
  ("storage-directive",directive),("storage-line",row),("storage-embedded",embedding),("storage-body",body),("storage-proc",block)]

abbrev Forms := Grammar.Retains shapes

structure Link (g : Rules) : Prop where
  forms : Forms g
  methods : MethodRules g
  values : StorageOp.Link g

end ViveProofs.CoreSyntax.Ebnf.StorageProc
