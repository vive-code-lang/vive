-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Spelling
import Vive.Editor.Surface

/-! The source name of a selected declaration matches the token or frame-word components of its destination. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Decl)
open Parser.Operands (render)

/-- A single literal spelling or the normalized spelling of a
    sequence with the displayed first and last token. -/
inductive Letters (name : String) : Token × Token → Prop
  | one (spell : t.text = name) : Letters name (t,t)
  | several (first_ : tokens.head? = some site.1) (last_ : tokens.getLast? = some site.2) (joined : render tokens = name) :
      Letters name site

theorem letters_after {d : Document} (ok : d.afterProc? ident line col = some site) : Letters ident site := by
  obtain ⟨_,_,word⟩ := after_iff.mp ok
  obtain ⟨_,_,_,first_,last_,full⟩ := word.parts
  exact .several first_ last_ full

theorem letters {d : Document} (site_ : d.findProcedure ident line col = some site) : Letters ident site := by
  rcases field.mp site_ with h|⟨_,t,found,rfl⟩
  · exact letters_after (after_iff.mpr h)
  obtain ⟨_,_,_,_,_,rfl⟩ := candidate found
  exact .one rfl

theorem declared (doc : Document) (d : Decl) : Letters d.name.text (declarationSite doc d) := by
  unfold declarationSite
  cases h : doc.afterProc? d.name.text d.name.line d.name.column with
  | none => simp;exact .one rfl
  | some pair =>
    simp only [Option.getD_some]
    repeat' first | exact .one rfl | exact letters_after h | split

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
