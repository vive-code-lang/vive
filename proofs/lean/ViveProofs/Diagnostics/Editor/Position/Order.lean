-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map
import ViveProofs.Grammar.Lexer.Locations

/-! The lexer emits non-overlapping tokens in increasing source position. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Site Token lexFrame)
open Grammar.Lexer (Scan tick Category)

def Ahead (initial target : Site) (gap : Nat) := initial.line < target.line ∨
  initial.line = target.line ∧ initial.column + gap ≤ target.column

theorem Ahead.relax (h : Ahead a b n) : Ahead a b 0 := by unfold Ahead at *; omega

theorem Ahead.trans (h : Ahead a b n) (tail : Ahead b c k) : Ahead a c (n+k) := by unfold Ahead at *; omega

private theorem Ahead.tick (s : Site) (c : Char) : Ahead s (Grammar.Lexer.tick s c) 1 := by
  unfold Grammar.Lexer.tick
  split <;> simp [Ahead,Site.atPosition]

private theorem Ahead.advance (s : Site) (xs : List Char) : Ahead s (Grammar.Lexer.advance s xs) xs.length := by
  induction xs generalizing s with
  | nil => simp [Ahead]
  | cons c cs ih => simpa [Nat.add_comm] using (Ahead.tick s c).trans (ih _)

def Before (a b : Token) := Ahead a.toSite b.toSite a.text.length

structure Ordered (start : Site) (ts : List Token) : Prop where
  sites : ∀ t ∈ ts, Ahead start t.toSite 0
  tokens : ts.Pairwise Before

private theorem marker (at_ : Site) (token : String) : Ahead at_ (at_.token token).toSite 0 := by
  simp [Ahead,Site.token]

private theorem Ordered.keep (cat : Category) {ts : List Token} {part : List Char}
    (prior : Ordered (Grammar.Lexer.advance s part) ts) : Ordered s (cat.keep s part ++ ts) := by
  have before_ : ∀ t ∈ ts, Ahead s t.toSite part.length :=
    fun t mem => (Ahead.advance s part).trans (prior.sites t mem)
  have old : Ordered s ts := ⟨fun t mem => (before_ t mem).relax,prior.tokens⟩
  unfold Category.keep
  split
  · refine ⟨List.forall_mem_cons.mpr ⟨marker s (String.mk part),old.sites⟩,List.pairwise_cons.mpr ⟨?_,old.tokens⟩⟩
    exact before_
  · exact old

theorem ordered (h : Scan mode path site chars result) :
    match result with | .ok ts => Ordered site ts | .error _ => True := by
  induction h with
  | eof => exact ⟨by simp [marker],by simp⟩
  | reject => exact True.intro
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | ok ts => exact ih.keep _
    | error _ => exact True.intro

theorem lexFrame_order (ok : lexFrame path text first = .ok ts) :
    Ordered (.atPosition first 1) ts.toList := ordered (Grammar.Lexer.lexMixed_ok_iff.mp ok)

end Position

end ViveProofs.Diagnostics.Editor
