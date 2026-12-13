-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Storage
import ViveProofs.CoreSyntax.Ebnf.MethodRules
import ViveProofs.Grammar.Shapes

/-! Shapes of a trusted provider’s target, optional effect and
    physical signature in the maintained Core storage grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Grammar (Rule Supplies)
open Grammar.Rule (literal token ref many)
local infixr:60 " ⋅ " => Rule.seq

abbrev generic := token "GENERIC-NAME"
abbrev name := token "NAME"
abbrev direct := token "C-SYMBOL"
abbrev read (op : Vive.Core.Foreign.HeaderRead) := literal op.mark ⋅ token "C-SYMBOL"
abbrev indirect := name
abbrev abiKind := Rule.alt (literal "c") (literal "vtable")
abbrev captures := Rule.optional (literal "bind" ⋅ name ⋅ many (literal "," ⋅ name))
abbrev callback := Rule.optional (literal "via" ⋅ generic ⋅ captures)
abbrev abi := Rule.optional (literal "abi" ⋅ token "ABI-SCHEMA")
abbrev label := name ⋅ many (literal "." ⋅ name)
abbrev subject := name ⋅ Rule.optional (literal ":" ⋅ name)
abbrev operands := label ⋅ literal "@" ⋅ subject
abbrev withEffect (mark : String) := literal mark ⋅ ref "provider-spec"

abbrev options := ref "foreign-target" ⋅ callback ⋅ Rule.optional (ref "provider-effect") ⋅ abi
abbrev head := Rule.optional (literal "pub") ⋅ literal "extern" ⋅ abiKind ⋅
  ref "foreign-mode" ⋅ literal "proc" ⋅ generic ⋅ literal "=" ⋅ options
abbrev foreign := head ⋅ ref "storage-signature"
abbrev extent := Rule.alt name (Rule.alt (literal "1") (literal "-"))
abbrev regionHead := Rule.optional (literal "pub") ⋅ literal "extern" ⋅ literal "region" ⋅
  literal "proc" ⋅ generic ⋅ literal "=" ⋅ name ⋅ extent ⋅ callback
abbrev region := regionHead ⋅ ref "storage-signature"

def shapes : Grammar.Rules := [
  ("foreign-target",read .member), ("foreign-target",read .constant), ("foreign-target",read .address),
  ("foreign-target",read .defined), ("foreign-target",read .size), ("foreign-target",read .alignment),
  ("foreign-target",direct), ("foreign-target",indirect), ("provider-spec",literal "pure"), ("provider-spec",operands),
  ("provider-effect",withEffect "effect"), ("provider-effect",withEffect "nowait"), ("storage-foreign",foreign),
  ("storage-foreign",region)]

structure Rules (g : Grammar.Rules) : Prop where
  forms : Supplies g shapes
  methods : MethodRules g
  modes : Storage g

end ViveProofs.CoreSyntax.Ebnf.Provider
