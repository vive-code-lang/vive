-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! The physical header, target alternatives and raw member rows in
    the storage grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar (Rule)
open Grammar.Rule (literal token ref many alt)
local infixr:60 " ⋅ " => Rule.seq

abbrev nl := token "NL"
abbrev names := many (token "ASM-NAME")
abbrev regs := many (token "ASM-CLOBBER")
abbrev target := alt (literal "x86_64" ⋅ many (token "X86-FEATURE"))
  (alt (literal "aarch64" ⋅ many (token "ARM-FEATURE")) (token "TARGET-MACRO" ⋅ names))
abbrev inputs := token "ASM-NAME" ⋅ names
abbrev inputMode := alt (literal "rm") (literal "scratch")
abbrev operand := literal "operand" ⋅ inputMode ⋅ inputs
abbrev member := alt (literal "clobber" ⋅ regs) (alt operand (literal "|" ⋅ token "ASM-TEXT"))
abbrev rows := many (ref "assembly-member" ⋅ nl)
abbrev section_ := literal "target" ⋅ ref "assembly-target" ⋅ nl ⋅ rows
abbrev part := ref "assembly-section"
abbrev sections := part ⋅ many part ⋅ literal "end" ⋅ nl
abbrev block := literal "private" ⋅ literal "asm" ⋅ literal "proc" ⋅ token "NAME" ⋅ ref "storage-signature" ⋅ sections

def shapes : Grammar.Rules := [
  ("assembly-target",target), ("assembly-member",member),
  ("assembly-section",section_), ("storage-assembly",block)]

abbrev Forms := Grammar.Retains shapes

structure Rules (g : Grammar.Rules) : Prop where
  forms : Forms g
  methods : MethodRules g

end ViveProofs.CoreSyntax.Ebnf.Assembly
