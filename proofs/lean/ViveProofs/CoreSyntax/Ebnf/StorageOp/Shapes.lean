-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure
import ViveProofs.CoreSyntax.StorageOp.Forms
import ViveProofs.CoreSyntax.Ebnf.ByteLayout

/-! Translate the declared operand roles and their operator families
    into the precise production shapes required of the paired C0
    grammar. A section is a named alternative of families. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageOp
open CoreSyntax.StorageOp (Role Family Section widths laneWidths sections wordOps moreOps)
open Grammar (Rules Rule)
open Grammar.Rule (literal token ref)

def term : Role → Rule
  | .name => token "NAME"
  | .tag => token "OPERAND-NAME"
  | .word => ref "storage-word"
  | .place => ref "place"
  | .view => ref "storage-view"
  | .integer => ref "storage-integer"
  | .width => ref "bit-width"
  | .lane => ref "lane-width"
  | .truth => ref "boolean-literal"
  | .member => token "FIELD-REF"
  | .layout => ref "byte-layout"

abbrev extent := token "BYTE-EXTENT"
abbrev view := Rule.alt (term .place) (token "QUOTED-BYTES")
abbrev arg := Rule.alt (term .place) (token "WORD-LITERAL")
abbrev slot := Rule.alt (token "OPERAND-NAME") (token "FIELD-PATH")
abbrev intArg := Rule.alt (term .word) (token "NEGATIVE-DECIMAL")
abbrev bits := Rule.alt (alternatives widths (by decide)) extent
abbrev lane := Rule.alt (alternatives laneWidths (by decide)) extent
abbrev truth := alternatives ["true","false"] (by decide)

def extend (r : Rule) : List Role → Option Role → Rule
  | [], none => r
  | [], some t => .seq r (.many (term t))
  | x::xs, other => .seq r (extend (term x) xs other)

def group (f : Family) := extend (alternatives f.verbs (List.cons_ne_nil _ _)) f.args f.extra

def either (f : α → Rule) (x : α) : List α → Rule
  | [] => f x
  | y::ys => .alt (f x) (either f y ys)

def shape (s : Section) := either group s.first s.more
def useSection (s : Section) := ref s.label

def values := either useSection wordOps moreOps

def roles : Rules := [("storage-word",arg),("storage-view",view),("place",slot),("storage-integer",intArg),
  ("bit-width",bits),("lane-width",lane),("boolean-literal",truth)]

def shapes : Rules := ("storage-value",values) :: roles ++ sections.map (fun s => (s.label,shape s))

abbrev Forms := Grammar.Retains shapes

structure Link (g : Rules) : Prop where
  forms : Forms g
  bytes : ByteRules g

theorem Link.role (s : Link g) (h : (k,form) ∈ roles) : g.lookup k = some form :=
  s.forms _ _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

theorem Link.group (s : Link g) (h : c ∈ sections) : g.lookup c.label = some (shape c) :=
  s.forms _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)))

end ViveProofs.CoreSyntax.Ebnf.StorageOp
