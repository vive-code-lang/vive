-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Syntax

/-! The optional effect annotation in an ordinary function header. Its
    singleton retains the located token of the authored spawn grant. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor)
open Vive.Surface.Parser (parseEffects)
open scoped Vive.Surface.Pass.Recursion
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

private theorem loop_reads (f : Unit → α → Vive.Surface.Parse (ForInStep α)) :
    Reads (forIn Lean.Loop.mk init f) s a t ↔ Steps (fun b s x t => Reads (f () b) s x t) init s a t :=
  forIn_iff f

theorem effects_iff : Reads parseEffects s val t ↔ Effects s val t := by
  simp only [parseEffects, reads_bind, reads_ite, reads_pure, reads_peek, reads_error, reads_take, reads_expect,
    exists_eq_left', exists_and_left, and_assoc, loop_reads]
  simp [and_assoc, exists_and_left, exists_eq_left']
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨head,start,h⟩)
    · exact .absent no
    rcases h with ⟨_,effects,u,steps,next,rfl,rfl⟩ | ⟨stop,next,rfl,rfl⟩
    · cases steps with
      | done end_ =>
        simp at end_
        obtain ⟨grant,stop,rfl,rfl⟩ := end_
        exact .spawn head start grant stop next
      | more first rest =>
        simp at first
        obtain ⟨grant,_,_,rfl,_⟩ := first
        -- A second effect must name spawn and be distinct from the first one.
        cases rest with
        | done second | more second _ =>
          simp [grant] at second
          exact (second.2.1 second.1.symm).elim
    · exact .empty head start stop next
  · intro h
    cases h with
    | absent head => exact .inl ⟨head,rfl,rfl⟩
    | empty head start stop next => exact .inr ⟨head,start,.inr ⟨stop,next,rfl,rfl⟩⟩
    | spawn head start grant stop next =>
      refine .inr ⟨head,start,.inl ⟨by simp [grant],_,_,?_,next,rfl,rfl⟩⟩
      exact .done (by simp [grant,stop])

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
