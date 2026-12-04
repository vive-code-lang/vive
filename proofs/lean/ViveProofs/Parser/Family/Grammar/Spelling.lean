-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Contents
import ViveProofs.Grammar.Layout.Bounds

/-! Recover the two delimiters and the exact payload from the
    consumed token sequence of a static header. The closing
    comma, when present, remains part of the original payload. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Grammar (Derives)
open Grammar.Lexical (vocabulary)
open Grammar.Layout (Brackets)
open Vive.Surface (Token)

structure Written (g : Rules) (p : Brackets) : Prop where
  lead : Derives g vocabulary leading p.lead
  left : p.left.text = "["
  middle : Derives g vocabulary (optional contents) p.body
  right : p.right.text = "]"

private theorem lead_nonempty (h : Derives g vocabulary leading xs) : xs ≠ [] := by
  cases h with
  | seq mark _ => cases mark; simp

private theorem delimiters (h : Derives g vocabulary bareTable xs) :
    ∃ (l r : Token) (body : List Token), xs = l :: (body ++ [r]) ∧ l.text = "[" ∧
      Derives g vocabulary (optional contents) body ∧ r.text = "]" := by
  cases h with
  | seq mark rest =>
    cases rest with
    | seq items end_ =>
      cases mark with
      | literal a =>
        cases end_ with
        | literal b => exact ⟨_,_,_,rfl,eq_of_beq a,items,eq_of_beq b⟩

theorem written (h : Derives g vocabulary bare xs) : ∃ p, Written g p ∧ p.raw = xs := by
  cases h with
  | @seq _ pre _ _ head span =>
    cases pre with
    | nil => exact (lead_nonempty head rfl).elim
    | cons x tail =>
      obtain ⟨l,r,body,rfl,left,items,right⟩ := delimiters span
      exact ⟨⟨x,tail,l,body,r⟩,⟨head,left,items,right⟩,rfl⟩

end Form

end ViveProofs.Parser.Family
