-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Item
import Vive.Editor.Surface

/-! A parsed declaration displays its original lexical token or the checked braced header span. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Decl lexFrame)
open Position (Spelling)

def SiteOf (path text : String) (d : Decl) := Written path text d.name.line d.name.column d.name.text
  (declarationSite (Document.parse path text) d)

private theorem declared_eq : declarationSite doc d = if framed d then
    (doc.afterProc? d.name.text d.name.line d.name.column).getD (d.name,d.name) else (d.name,d.name) := rfl

theorem literal (source : Spelling text d.name) : SiteOf path text d := by
  unfold SiteOf
  rw [declared_eq]
  by_cases h : framed d
  · rw [if_pos h]
    cases site : (Document.parse path text).afterProc? d.name.text d.name.line d.name.column
    · exact .direct source rfl rfl (Nat.le_refl _)
    · have pos := source.line
      obtain ⟨s⟩ := (after_iff.mp site).printed (by omega)
      exact .parts s
  rw [if_neg h]
  exact .direct source rfl rfl (Nat.le_refl _)

theorem braced (h : framed d) (src : Declared path text d.name.text d.name.line d.name.column) : SiteOf path text d := by
  unfold SiteOf
  rw [declared_eq,if_pos h,after_iff.mpr src.raw]
  exact .parts src.printed

theorem site (h : Known ts d) (stream : Grammar.Lexer.LocatedStream mode (.atPosition 1 1) text.toList ts.toList)
    (aligned_ : framed d → lexFrame path text 1 = .ok ts) : SiteOf path text d := by
  cases h with
  | literal token_ =>
    obtain ⟨s⟩ := real_at stream token_
    exact literal s
  | braced kind same proc location =>
    obtain ⟨src⟩ := parsed_header proc (same.symm ▸ aligned_ kind)
    apply braced kind
    rw [location]
    exact src

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
