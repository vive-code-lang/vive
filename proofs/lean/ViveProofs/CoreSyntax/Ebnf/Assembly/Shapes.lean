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
abbrev regs := many (token "ASM-NAME")
abbrev native := alt (literal "aarch64") (token "TARGET-MACRO")
abbrev target := alt (literal "x86_64" ⋅ many (token "X86-FEATURE")) (native ⋅ regs)
abbrev member := alt (literal "clobber" ⋅ regs) (literal "|" ⋅ token "ASM-TEXT")
abbrev rows := many (ref "assembly-member" ⋅ nl)
abbrev section_ := literal "target" ⋅ ref "assembly-target" ⋅ nl ⋅ rows
abbrev part := ref "assembly-section"
abbrev sections := part ⋅ many part ⋅ literal "end" ⋅ nl
abbrev block := literal "private" ⋅ literal "asm" ⋅ literal "proc" ⋅ token "NAME" ⋅ ref "storage-signature" ⋅ sections

def shapes : Grammar.Rules := [
  ("assembly-target",target), ("assembly-member",member),
  ("assembly-section",section_), ("storage-assembly",block)]

abbrev Forms := Grammar.Retains shapes

instance : Decidable (Forms g) := decidable_of_iff
  (∀ p ∈ shapes, g.lookup p.1 = some p.2)
  ⟨fun h n r m => h (n,r) m,fun h _ m => h _ _ m⟩

structure Rules (g : Grammar.Rules) : Prop where
  forms : Forms g
  methods : MethodRules g

end ViveProofs.CoreSyntax.Ebnf.Assembly
