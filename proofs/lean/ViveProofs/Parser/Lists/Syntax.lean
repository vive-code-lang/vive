-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Lists
import ViveProofs.Parser.Syntax

/-! Comma lists and parenthesized groups preserve the grammar of each item. -/
namespace ViveProofs.Parser
open Vive.Surface (Cursor)
open Grammar (Rule Rules)
open Grammar.Rule (literal many optional)
local infixr:60 " ⋅ " => Rule.seq

variable {α : Type} {r : Cursor → α → Cursor → Prop}

def itemsShape (item : Rule) := item ⋅ many (literal "," ⋅ item)

def parensShape (item : Rule) := literal "(" ⋅ optional (itemsShape item) ⋅ literal ")"

def Expresses (r : Cursor → α → Cursor → Prop) (g : Rules) (shape : Rule) : Prop :=
  ∀ {s a t}, r s a t → Syntax g shape s t

theorem Commas.produces (h : Commas r s xs t) (item : Produces g b r) :
    Span s t ∧ Syntax g (many (literal "," ⋅ b)) s t := by
  induction h with
  | stop => exact ⟨.refl,.none⟩
  | more comma head _ ih =>
    obtain ⟨span,tree⟩ := item head
    obtain ⟨after,rest⟩ := ih
    exact ⟨(Span.advance.trans span).trans after,((Syntax.literal comma).seq tree).more rest⟩

theorem Separated.produces (h : Separated r s xs t) (item : Produces g b r) :
    Span s t ∧ Syntax g (itemsShape b) s t := by
  cases h with
  | first head tail =>
    obtain ⟨span,first⟩ := item head
    obtain ⟨after,rest⟩ := tail.produces item
    exact ⟨span.trans after,first.seq rest⟩

theorem Separated.syntax (h : Separated r s xs t) (move : Framed r)
    (ok : Expresses r g b) : Syntax g (itemsShape b) s t :=
  (h.produces (fun x => ⟨move x,ok x⟩)).2

theorem Parens.syntax (h : Parens r s xs t) (move : Framed r)
    (ok : Expresses r g b) :
    Syntax g (parensShape b) s t := by
  cases h with
  | empty op cl => exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal cl))
  | items op _ body cl =>
    exact (Syntax.literal op).seq ((body.syntax move ok).present.seq (Syntax.literal cl))

theorem LocatedName.syntax (h : LocatedName s n t) : Syntax g (.token "IDENT") s t := by
  cases h with | token v => exact .ident v

end ViveProofs.Parser
