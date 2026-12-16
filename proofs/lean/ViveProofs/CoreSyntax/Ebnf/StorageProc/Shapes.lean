-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Form
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Rules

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
abbrev data := alt (ref "storage-value") (ref "storage-request")
abbrev primitive := data ⋅ tail_

namespace Request

abbrev reg := ref "place"
abbrev arg := ref "storage-bank-operand"
abbrev operand := alt reg (token "DECIMAL-WORD")
abbrev copy := literal "copy" ⋅ reg ⋅ arg ⋅ reg ⋅ arg ⋅ arg
abbrev save := literal "save" ⋅ reg ⋅ arg
abbrev restore := literal "restore" ⋅ reg ⋅ reg
abbrev view := literal "views" ⋅ reg ⋅ ref "view-program"
abbrev channel := alternatives Protocol.slotCommands (by decide) ⋅ reg
def queries := ["type.size","type.align","type.all_bits_valid",
  "type.bit_width","type.bit_mask","type.msb_mask","type.is_signed",
  "type.fraction_bits","type.exponent_bits","type.exponent_bias"]
abbrev layout := alternatives queries (by decide) ⋅ reg ⋅ token "LAYOUT-TYPE"
abbrev syntax_ := alt copy (alt save (alt restore (alt view (alt channel layout))))

end Request

abbrev instruction := alt (ref "instruction") (alt (ref "storage-call") primitive)
abbrev row := Ordinary.lineWith op

abbrev visible := Rule.optional (literal "pub" ⋅ Rule.optional (literal "policy"))
abbrev first := literal "proc" ⋅ ref "storage-header"
abbrev header := visible ⋅ first
abbrev head_ := ref "storage-proc-header"
abbrev locals := literal "locals" ⋅ token "LOCAL-SLOTS" ⋅ nl
abbrev tabulate := literal "tabulate" ⋅ Rule.optional (ref "table-width") ⋅ token "NAT" ⋅ nl
abbrev stage := literal "stage" ⋅ literal "results" ⋅ nl
abbrev directive := alt locals (alt tabulate stage)
abbrev directives := many (ref "storage-directive")
abbrev lines := many (ref "storage-line")
abbrev body := directives ⋅ lines
abbrev close := literal "end" ⋅ nl
abbrev block := head_ ⋅ ref "storage-body" ⋅ close

def shapes : Rules := [("storage-proc-header",header),("storage-instruction",instruction),
  ("storage-request",Request.syntax_),("storage-bank-operand",Request.operand),
  ("storage-directive",directive),("storage-line",row),
  ("unwind-item",Ordinary.unwindItem),("unwind-row",Ordinary.unwind),
  ("storage-body",body),("storage-proc",block)]

abbrev Forms := Grammar.Retains shapes

structure Link (g : Rules) : Prop where
  forms : Forms g
  methods : MethodRules g
  values : StorageOp.Link g

end ViveProofs.CoreSyntax.Ebnf.StorageProc
