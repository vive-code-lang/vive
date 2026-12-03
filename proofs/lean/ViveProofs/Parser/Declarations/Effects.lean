-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Syntax

/-! The optional effect annotation in an ordinary function header. Its
    singleton retains the located token of the authored spawn grant. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor)
open Vive.Surface.Parser (effectName effectSet parseEffects)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref)
local infixr:60 " ⋅ " => Rule.seq

private def emptyShape := literal "!" ⋅ literal "{" ⋅ literal "}"
private def singletonShape := literal "!" ⋅ literal "{" ⋅ ref "effect" ⋅ literal "}"

def effectShapes : Rules :=
  [("effect",literal "spawn"), ("effects",emptyShape), ("effects",singletonShape)]

inductive Effects (s : Cursor) : Option (Array Token) → Cursor → Prop
  | absent (head : (token s).text ≠ "!") : Effects s none s
  | empty (head : (token s).text = "!") (start : (token (advance s)).text = "{")
      (stop : (token (advance (advance s))).text = "}")
      (next : (token (advance (advance (advance s)))).text ≠ "!") :
      Effects s (some #[]) (advance (advance (advance s)))
  | spawn (head : (token s).text = "!") (start : (token (advance s)).text = "{")
      (grant : (token (advance (advance s))).text = "spawn")
      (stop : (token (advance (advance (advance s)))).text = "}")
      (next : (token (advance (advance (advance (advance s))))).text ≠ "!") :
      Effects s (some #[token (advance (advance s))]) (advance (advance (advance (advance s))))

inductive EffectSet (s : Cursor) : Array Token → Cursor → Prop
  | empty (open_ : (token s).text = "{") (close : (token (advance s)).text = "}") :
      EffectSet s #[] (advance (advance s))
  | grant (open_ : (token s).text = "{") (name : (token (advance s)).text = "spawn")
      (close : (token (advance (advance s))).text = "}") :
      EffectSet s #[token (advance s)] (advance (advance (advance s)))

theorem effect_name_iff : Reads effectName s val t ↔ (token s).text = "spawn" ∧ token s = val ∧ advance s = t := by
  simp [effectName,reads_ite,and_assoc,exists_and_left,exists_eq_left']

theorem effect_set_iff : Reads effectSet s val t ↔ EffectSet s val t := by
  simp [effectSet,effect_name_iff,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨open_,(⟨_,name,cl,rfl,rfl⟩ | ⟨cl,rfl,rfl⟩)⟩
    · exact .grant open_ name cl
    · exact .empty open_ cl
  · intro h
    cases h <;> simp_all

theorem effects_iff : Reads parseEffects s val t ↔ Effects s val t := by
  simp [parseEffects,reads_ite,effect_set_iff,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨open_,_,_,set_,next,rfl,rfl⟩)
    · exact .absent no
    cases set_ with
    | empty start close => exact .empty open_ start close next
    | grant start name close => exact .spawn open_ start name close next
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | empty head start close next => exact .inr ⟨head,_,_,.empty start close,next,rfl,rfl⟩
    | spawn head start grant close next => exact .inr ⟨head,_,_,.grant start grant close,next,rfl,rfl⟩

theorem Effects.span (h : Effects s value t) : Span s t := by
  cases h with
  | absent => exact .refl
  | empty => exact Span.advance.trans (Span.advance.trans .advance)
  | spawn => exact (Span.advance.trans .advance).trans (Span.advance.trans .advance)

theorem Effects.syntax (h : Effects s value t) (forms : Supplies g effectShapes) :
    Syntax g (.optional (ref "effects")) s t := by
  cases h with
  | absent => exact .absent
  | empty head start stop =>
    have body := (Syntax.literal (g := g) head).seq ((Syntax.literal start).seq (Syntax.literal stop))
    exact (body.grant (forms "effects" emptyShape (by simp [effectShapes]))).present
  | spawn head start grant stop =>
    have effect := (Syntax.literal grant).grant (forms "effect" (literal "spawn") (by simp [effectShapes]))
    have body := (Syntax.literal head).seq ((Syntax.literal start).seq (effect.seq (Syntax.literal stop)))
    exact (body.grant (forms "effects" singletonShape (by simp [effectShapes]))).present

end ViveProofs.Parser.Declarations
