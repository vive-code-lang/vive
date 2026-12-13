-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Derivation

/-! Production shapes for the typed procedure and method headers,
    and for a binding from an application to its implementation. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Grammar.Rule (literal token ref)
local infixr:60 " ⋅ " => Rule.seq

namespace MethodRules

def authority := Rule.optional (Rule.alt (literal "!{spawn}") (literal "!{}"))

def signature := Rule.alt (literal "in" ⋅ token "TYPED-SLOTS")
  (literal "(" ⋅ token "GROUPED-SLOTS" ⋅ literal ")") ⋅ literal "ok" ⋅ token "LIVE-NAMES" ⋅
  literal "err" ⋅ token "LIVE-NAMES" ⋅ authority ⋅ token "NL"

def head := token "GENERIC-NAME" ⋅ Rule.optional (literal "cold") ⋅
  Rule.optional (literal "deadlock_free") ⋅ ref "storage-signature"

def method := Rule.optional (literal "private") ⋅ literal "method" ⋅ ref "storage-header"

def binding := literal "bind" ⋅ token "GENERIC-NAME" ⋅ token "GENERIC-NAME" ⋅ token "NL"

end MethodRules

structure MethodRules (g : Rules) : Prop where
  signature_ : g.lookup "storage-signature" = some MethodRules.signature
  header : g.lookup "storage-header" = some MethodRules.head
  methods : g.lookup "storage-method" = some MethodRules.method
  bindings : g.lookup "storage-binding" = some MethodRules.binding

instance : Decidable (MethodRules g) := decidable_of_iff
  (g.lookup "storage-signature" = some MethodRules.signature ∧
    g.lookup "storage-header" = some MethodRules.head ∧
    g.lookup "storage-method" = some MethodRules.method ∧
    g.lookup "storage-binding" = some MethodRules.binding)
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun h => ⟨h.signature_,h.header,h.methods,h.bindings⟩⟩

end ViveProofs.CoreSyntax.Ebnf
