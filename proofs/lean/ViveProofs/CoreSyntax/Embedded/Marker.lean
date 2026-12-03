-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Braced
import ViveProofs.CoreSyntax.Unicode.Lines
import ViveProofs.Grammar.Lexer.Transition

/-! A Core end marker can close an embedded procedure at the
    beginning of a physical row outside the Surface braces. Its
    spelling includes Core whitespace and trailing comment syntax. -/
namespace ViveProofs.CoreSyntax.Embedded
open Text (Suffix width)
open Unicode (FirstLine Sentence)
open Vive.Source (lineEnd lineTokens)
open Vive.Source.Rows (Row)
open Vive.Source.Braced (marker nest)
open Vive.Surface (Site)
open Grammar.Lexer (Category)

def Marker (text : String) (pos : Nat) (site : Site) (src : List Char) (r : Row) :=
  site.column = 1 ∧ ∃ part rest, FirstLine src part rest ∧ Sentence part ["end"] ∧
    r = ⟨site.line,text,⟨pos⟩,⟨pos+width part⟩⟩

theorem marker_iff (h : Suffix text pos src) :
    marker text pos site.line site.column = some r ↔ Marker text pos site src r := by
  unfold marker
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro yes
    split at yes
    · rename_i ready
      split at yes
      · rename_i line
        obtain ⟨part,rest,first,eq,body⟩ := (Unicode.physicalLine_iff h).mp ⟨rfl,line⟩
        rw [eq] at yes
        exact ⟨ready,_,_,first,body,(Option.some.inj yes).symm⟩
      · cases yes
    · cases yes
  · rintro ⟨a,part,rest,first,body,rfl⟩
    obtain ⟨eq,lex⟩ := (Unicode.physicalLine_iff h).mpr ⟨part,rest,first,rfl,body⟩
    rw [if_pos a,eq,if_pos lex]

def Outside (text : String) (pos : Nat) (site : Site) (src : List Char) :=
  ∀ r, ¬ Marker text pos site src r

theorem outside_iff (h : Suffix text pos src) :
    marker text pos site.line site.column = none ↔ Outside text pos site src := by
  simp only [Outside,←marker_iff h]
  cases marker text pos site.line site.column <;> simp

/-- Only complete visible braces affect the depth. Comment spans
    have no spelling and quotes retain their delimiters. -/
def afterDepth (depth : Nat) (kind : Category) (piece : List Char) :=
  if kind.visible then
    if piece = ['{'] then depth+1 else if piece = ['}'] then depth-1 else depth
  else depth

theorem nest_eq (kind : Category) : nest d (kind.emitted piece) = afterDepth d kind piece := by
  unfold afterDepth Category.emitted
  cases kind.visible
  · rfl
  · by_cases open_ : piece = ['{']
    · subst piece; simp [nest]
    by_cases close : piece = ['}']
    · subst piece; simp [nest]
    have a : String.mk piece ≠ "{" := fun e => open_ (congrArg String.toList e)
    have b : String.mk piece ≠ "}" := fun e => close (congrArg String.toList e)
    simp [nest,open_,close,a,b]

end ViveProofs.CoreSyntax.Embedded
