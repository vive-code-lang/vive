-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Site
import ViveProofs.Grammar.Lexer.Profiles

/-! Source provenance of a declared name under the value and frame lexer profiles. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Decl lex lexFrame)
open Grammar.Lexer (Scan SameNumbers lex_ok_iff lexMixed_ok_iff lexMixed_of_lex)
open Inference.Origins.Package (ElementAt)

private theorem relocated (h : Scan mode a start_ text (.ok ts)) : Scan mode b start_ text (.ok ts) := by
  generalize ok : Except.ok ts = result at h
  induction h generalizing ts with
  | eof => exact .eof
  | reject _ => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error _ => cases ok
    | ok tokens => exact .consume best live (ih rfl)

/-- A braced declaration admitted by the strict value lexer can use
    the braced reader's stream when both successful tokenizations
    agree. This condition is automatic for ordinary declarations. -/
def Compatible (text : String) (d : Decl) :=
  framed d → ∀ path ts, lex path text 1 = .ok ts → lexFrame path text 1 = .ok ts

theorem compatible (h : SameNumbers text.toList) : Compatible text d := fun _ _ _ lex_ => lexMixed_of_lex lex_ h

theorem plain (h : ¬framed d) : Compatible text d := fun yes => (h yes).elim

theorem acquired (src : ElementAt role file text d) (profile_ : Compatible text d) : SiteOf path text d := by
  obtain ⟨mode,ts,_,_,lex_,ctx,item⟩ := src
  refine site (identified item ctx) lex_.locations ?_
  intro special
  cases mode
  · exact profile_ special _ _ (lex_ok_iff.mpr (relocated lex_))
  · exact lexMixed_ok_iff.mpr (relocated lex_)

theorem parsed_value (parse_ : Vive.Surface.parseModule file text role = .ok m) (member : d ∈ m.declarations)
    (profile_ : Compatible text d) : SiteOf path text d := acquired (Inference.Origins.Package.parsed_item_at parse_ member) profile_

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
