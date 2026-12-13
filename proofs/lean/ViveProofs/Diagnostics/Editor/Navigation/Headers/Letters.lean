-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Spelling

/-! The source name of a selected declaration matches the token or frame-word components of its destination. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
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

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
