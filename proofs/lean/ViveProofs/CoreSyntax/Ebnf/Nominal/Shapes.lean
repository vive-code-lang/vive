-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Shapes

/-! Terminal sequences needed to derive the storage declarations
    and their shared member clauses in the Core reference. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar (Rules Rule)
open Grammar.Rule (literal token ref many)
local infixr:60 " ⋅ " => Rule.seq

abbrev mod (w : String) := Rule.optional (literal w)
abbrev opt (rule : String) := Rule.optional (ref rule)
abbrev name := token "NAME"
abbrev symbol := token "SYMBOL"
abbrev generic := token "GENERIC-NAME"
abbrev nl := token "NL"
abbrev typed := ref "typed-slot"

abbrev representation := literal "repr" ⋅ literal "C"
abbrev alignment := literal "align" ⋅ token "NAT"
abbrev allocation := literal "allocator" ⋅ literal "c" ⋅ token "C-SYMBOL" ⋅ token "C-SYMBOL"
abbrev disposal := literal "dispose" ⋅ mod "clobbers_fp" ⋅ Rule.alt (literal "c" ⋅ token "C-SYMBOL") (literal "via" ⋅ symbol)
abbrev extensionFile := literal "open" ⋅ literal "in" ⋅ token "PATH"
abbrev attrs := Rule.optional extensionFile ⋅ Rule.optional representation ⋅ Rule.optional alignment ⋅ Rule.optional allocation ⋅ Rule.optional disposal
abbrev via := literal "via" ⋅ name
abbrev anchored := literal "anchored" ⋅ ref "storage-type" ⋅ Rule.optional via
abbrev paired := literal "paired" ⋅ name ⋅ name
abbrev flags (a b : String) := literal a ⋅ mod b
abbrev member := token "CORE-NAME"
abbrev choices := Rule.alt (literal "*") (member ⋅ many member)
abbrev selected := member ⋅ literal "(" ⋅ choices ⋅ literal ")" ⋅ literal ":" ⋅ ref "storage-type"
abbrev lastField := Rule.alt typed (ref "selected-field")
abbrev field := opt "field-markers" ⋅ many member ⋅ lastField
abbrev uses := literal "derive" ⋅ ref "derived-use" ⋅ many (ref "derived-use")
abbrev tail := opt "derived-uses" ⋅ nl
abbrev product := opt "record-origin" ⋅ many (ref "record-field") ⋅ tail
abbrev payloadGroup := many member ⋅ typed
abbrev arm := token "CORE-NAME" ⋅ many payloadGroup
abbrev methodSlot := mod "edit" ⋅ typed
abbrev method := name ⋅ many methodSlot
abbrev sequence (item : String) := ref item ⋅ many (literal "|" ⋅ ref item)
abbrev arms := sequence "storage-arm"
abbrev methods := sequence "vtable-member"

abbrev body := generic ⋅ ref "record-layout" ⋅ ref "storage-product"
abbrev record := mod "private" ⋅ mod "mobile" ⋅ literal "record" ⋅ body
abbrev either (s : String) := Rule.optional (Rule.alt (literal "private") (literal s))
abbrev resource := either "mobile" ⋅ literal "resource" ⋅ body
abbrev host := literal "host" ⋅ symbol ⋅ ref "storage-product"
abbrev owner := literal "opaque" ⋅ symbol ⋅ nl
abbrev options := generic ⋅ opt "record-origin" ⋅ mod "=" ⋅ ref "storage-arms" ⋅ tail
abbrev variant := either "sealed" ⋅ mod "mobile" ⋅ literal "variant" ⋅ options
abbrev vtable := mod "private" ⋅ literal "record" ⋅ symbol ⋅ literal "vtable" ⋅ ref "vtable-members" ⋅ nl

abbrev nominal := ref "storage-nominal"

def shapes : Rules := [
  ("storage-nominal",ref "storage-record"), ("storage-nominal",ref "storage-resource"),
  ("storage-nominal",ref "storage-variant"), ("storage-nominal",ref "storage-host"),
  ("storage-nominal",ref "storage-opaque"), ("storage-nominal",ref "storage-vtable"),
  ("record-layout",attrs), ("record-origin",anchored), ("record-origin",paired),
  ("field-markers",flags "order" "read"), ("field-markers",flags "read" "order"), ("record-field",field),
  ("selected-field",selected),
  ("derived-use",literal "copy"), ("derived-use",literal "forget"), ("derived-use",literal "share"),
  ("derived-uses",uses), ("storage-product",product), ("storage-arm",arm), ("storage-arms",arms),
  ("storage-record",record), ("storage-resource",resource), ("storage-host",host), ("storage-opaque",owner),
  ("vtable-member",method), ("vtable-members",methods),
  ("storage-variant",variant), ("storage-vtable",vtable)]

end ViveProofs.CoreSyntax.Ebnf.Nominal
