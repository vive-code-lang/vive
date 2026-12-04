-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout
import ViveProofs.Grammar.Lexer.Windows

/-! Ordered physical lines and marker-free tokens follow from
    the production scalar scan. Before a marker is inserted the
    original vocabulary's derivations carry into logical layout. -/
namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

def Unmarked (ts : List Token) := ∀ t ∈ ts, marker t = false

def Sorted (ts : List Token) := ts.Pairwise (fun a b => a.line ≤ b.line)

private theorem angle (h : Lexer.Lexeme mode ('<'::cs)) : cs.length < 3 := by
  cases h with
  | name n =>
    have impossible : ¬Lexical.Initial '<' := by unfold Lexical.Initial; decide
    exact (impossible n.1).elim
  | number n => exact ((by decide : ¬Lexer.Digit false '<') n.first).elim
  | punctuation p => cases p <;> simp
  | quoted _ q _ => exact ((by decide : ¬Lexer.Quote '<') q).elim

private theorem unmarked (h : Lexer.Lexeme mode (t : Token).text.toList) : marker t = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [marker,Bool.or_eq_true,beq_iff_eq] at hit
  rcases hit with ((text|text)|text) <;> rw [text] at h <;> have := angle h <;> contradiction

private theorem in_order (h : Lexer.Window site src a b) : a.line ≤ b.line := by
  obtain ⟨pre,gap,_,_,left,right⟩ := h
  have l := congrArg Vive.Surface.Site.line left
  have r := congrArg Vive.Surface.Site.line right
  simp only [Lexer.advance_line,List.count_append,Vive.Surface.Token.toSite] at l r
  omega

theorem scanned (h : Lexer.Scan mode path site src (.ok ts)) : Sorted ts.dropLast ∧ Unmarked ts.dropLast := by
  obtain ⟨body,split,items⟩ := h.locations
  have positions := h.windows
  change ts.Pairwise _ at positions
  rw [split,List.pairwise_append] at positions
  rw [split,List.dropLast_concat]
  constructor
  · apply List.Pairwise.imp_of_mem _ positions.1
    intro a b _ hit w
    apply in_order
    apply w
    exact fun e => Lexer.Lexeme.not_eof (e ▸ (items _ hit).form)
  · exact fun t mem => unmarked (items _ mem).form

private theorem terminal (safe : marker t = false) (hit : Lexical.vocabulary.token kind t) :
    vocabulary.token kind t := by
  unfold vocabulary
  dsimp only
  split <;> simp_all [Lexical.vocabulary]

theorem carry (h : Derives g Lexical.vocabulary r ts) (ok : Unmarked ts) : Derives g vocabulary r ts := by
  induction h with
  | literal hit => exact .literal (by simp [vocabulary,hit,ok _ (.head _)])
  | token hit => exact .token (terminal (ok _ (.head _)) hit)
  | ref hit _ ih => exact .ref hit (ih ok)
  | left _ ih => exact .left (ih ok)
  | right _ ih => exact .right (ih ok)
  | seq _ _ a b =>
    obtain ⟨l,r⟩ := List.forall_mem_append.mp ok
    exact .seq (a l) (b r)
  | absent => exact .absent
  | present _ ih => exact .present (ih ok)
  | nil => exact .nil
  | more _ _ a b =>
    obtain ⟨l,r⟩ := List.forall_mem_append.mp ok
    exact .more (a l) (b r)

end ViveProofs.Grammar.Layout
