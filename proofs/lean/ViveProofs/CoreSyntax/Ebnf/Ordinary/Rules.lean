-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! Shapes of the clauses, physical lines and complete procedures
    in the ordinary Core source grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (literal token ref many)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

namespace Ordinary

def name := token "NAME"
def type_ := literal ":" ⋅ token "TYPE"
def vacancy := Rule.optional (literal "?") ⋅ type_
def annotation (input : Bool) := if input then vacancy else type_
def place (input : Bool) := name ⋅ Rule.optional (annotation input)
def field := place true
def formal := Rule.optional (literal "val") ⋅ field
def special := ref "frame-ref" ∥ ref "capability"
def entryItem := ref "formal" ∥ special
def entries := ref "entry-item" ⋅ many (ref "entry-item")
def signature := literal "-" ∥ entries
def live := place false
def exitItem := live ∥ special
def inherited := literal "=" ⋅ many (ref "exit-item")
def results := ref "exit-item" ⋅ many (ref "exit-item")
def exits := literal "-" ∥ inherited ∥ results
def label := name ⋅ literal ":"
def unwindItem :=
  let place := ref "place"
  place ∥ literal "{" ⋅ Rule.optional (token "OPERAND-NAME" ⋅ literal "=") ⋅ place ⋅ many place ⋅ literal "}"
def unwind := literal "unwind" ⋅ ref "unwind-item" ⋅ many (ref "unwind-item") ⋅ token "NL"
def lineWith (op : Rule) := Rule.optional label ⋅ Rule.optional op ⋅ token "NL" ∥ ref "unwind-row"
def line := lineWith (ref "instruction")
def block := token "NL" ⋅ many (ref "line") ⋅ literal "end" ⋅ token "NL"
def prefixName := name ⋅ Rule.optional (literal "?")
def typedName := name ⋅ Rule.optional (literal "?") ⋅ literal ":" ⋅ token "TYPE" ⋅ Rule.optional (literal ",")
def groupMode := Rule.optional (literal "val" ∥ literal "read" ∥ literal "edit")
def slotGroup := groupMode ⋅ many prefixName ⋅ typedName ∥ special ⋅ Rule.optional (literal ",")
def entryClause := literal "in" ⋅ ref "signature-list" ∥ literal "(" ⋅ many (ref "typed-slot-group") ⋅ literal ")"
def args := entryClause ⋅ literal "ok" ⋅ ref "exit-list" ⋅ literal "err" ⋅ ref "exit-list" ⋅ MethodRules.authority
def flags := Rule.optional (literal "cold") ⋅ Rule.optional (literal "deadlock_free") ⋅ args
def visibility := Rule.optional (literal "pub" ⋅ Rule.optional (literal "policy"))
def rawHeader := visibility ⋅ literal "proc" ⋅ name ⋅ flags
def procedure := (ref "raw-header" ∥ token "ROLE-HEADER" ⋅ literal "=" ⋅ literal "core" ⋅
  Rule.optional (literal "(" ⋅ name ⋅ literal ")")) ⋅ block

end Ordinary

structure OrdinaryRules (g : Rules) : Prop where
  formal : g.lookup "formal" = some Ordinary.formal
  entryItem : g.lookup "entry-item" = some Ordinary.entryItem
  signature : g.lookup "signature-list" = some Ordinary.signature
  exitItem : g.lookup "exit-item" = some Ordinary.exitItem
  exits : g.lookup "exit-list" = some Ordinary.exits
  line : g.lookup "line" = some Ordinary.line
  unwindItem : g.lookup "unwind-item" = some Ordinary.unwindItem
  unwind : g.lookup "unwind-row" = some Ordinary.unwind
  slotGroup : g.lookup "typed-slot-group" = some Ordinary.slotGroup
  rawHeader : g.lookup "raw-header" = some Ordinary.rawHeader
  procedure : g.lookup "procedure" = some Ordinary.procedure

instance : Decidable (OrdinaryRules g) := decidable_of_iff
  (g.lookup "formal" = some Ordinary.formal ∧
    g.lookup "entry-item" = some Ordinary.entryItem ∧
    g.lookup "signature-list" = some Ordinary.signature ∧
    g.lookup "exit-item" = some Ordinary.exitItem ∧
    g.lookup "exit-list" = some Ordinary.exits ∧
    g.lookup "line" = some Ordinary.line ∧
    g.lookup "unwind-item" = some Ordinary.unwindItem ∧
    g.lookup "unwind-row" = some Ordinary.unwind ∧
    g.lookup "typed-slot-group" = some Ordinary.slotGroup ∧
    g.lookup "raw-header" = some Ordinary.rawHeader ∧
    g.lookup "procedure" = some Ordinary.procedure)
  ⟨fun ⟨a,b,c,d,e,f,n,u,g,h,i⟩ => ⟨a,b,c,d,e,f,n,u,g,h,i⟩,
    fun h => ⟨h.formal,h.entryItem,h.signature,h.exitItem,h.exits,h.line,h.unwindItem,h.unwind,h.slotGroup,h.rawHeader,h.procedure⟩⟩

end ViveProofs.CoreSyntax.Ebnf
