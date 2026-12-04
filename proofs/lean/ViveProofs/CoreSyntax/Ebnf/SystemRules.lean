-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Family
import ViveProofs.CoreSyntax.Ebnf.Library

/-! The maintained System production groups operators with the
    same argument roles. Primitive word operands and decimal bank
    operands have distinct literal readers. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (token ref)
open SystemOp (Role Family)

namespace SystemRules

def operand := Rule.alt (token "NAME") (token "WORD-LITERAL")
def bank := Rule.alt (token "NAME") (token "DECIMAL-WORD")

def role : Role → Rule
  | .name => token "NAME"
  | .value => ref "operand"
  | .decimal => ref "bank-operand"

def extend (term : Rule) : List Role → Rule
  | [] => term
  | r::rs => .seq term (extend (role r) rs)

def group (f : Family) := extend (alternatives f.verbs (List.cons_ne_nil _ _)) f.roles

def collect (f : Family) : List Family → Rule
  | [] => group f
  | x::xs => .alt (group f) (collect x xs)

def code := collect SystemOp.updates SystemOp.others

end SystemRules

structure SystemRules (g : Rules) : Prop where
  primitive : g.lookup "system-op" = some SystemRules.code
  word : g.lookup "operand" = some SystemRules.operand
  decimal : g.lookup "bank-operand" = some SystemRules.bank

instance : Decidable (SystemRules g) := decidable_of_iff
  (g.lookup "system-op" = some SystemRules.code ∧ g.lookup "operand" = some SystemRules.operand ∧
    g.lookup "bank-operand" = some SystemRules.bank)
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.primitive,h.word,h.decimal⟩⟩

end ViveProofs.CoreSyntax.Ebnf
