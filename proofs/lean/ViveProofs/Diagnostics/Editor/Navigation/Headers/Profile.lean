-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Site
import ViveProofs.Grammar.Lexer.Profiles

/-! Source provenance of a declared name under the value and frame lexer profiles. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Decl lex lexFrame)
open Grammar.Lexer (Scan lex_ok_iff lexMixed_ok_iff lexMixed_of_lex)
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

theorem acquired (src : ElementAt role file text d) : SiteOf path text d := by
  obtain ⟨mode,ts,_,_,lex_,ctx,item⟩ := src
  refine site (identified item ctx) lex_.locations ?_
  intro _
  cases mode
  · exact lexMixed_of_lex (lex_ok_iff.mpr (relocated lex_))
  · exact lexMixed_ok_iff.mpr (relocated lex_)

theorem parsed_value (parse_ : Vive.Surface.parseModule file text role = .ok m) (member : d ∈ m.declarations) :
    SiteOf path text d := acquired (Inference.Origins.Package.parsed_item_at parse_ member)

theorem paired (src : Inference.Origins.Package.AtMode true role file text d) : SiteOf path text d :=
  acquired ⟨true,src⟩

theorem manifest {parsed : Vive.Surface.ParsedModule} (raw : Effects.Package.Manifest.Parsed file target text unit frame)
    (found : unit = some parsed) (mem : d ∈ parsed.declarations) : SiteOf path text d := by
  cases raw with
  | ordinary _ ok =>
    cases found
    exact parsed_value ok mem
  | mixed _ run =>
    split at found <;> try contradiction
    cases found
    exact paired (Inference.Origins.Package.mixed_item_at run mem)

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
