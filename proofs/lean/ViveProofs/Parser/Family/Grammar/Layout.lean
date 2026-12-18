-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Brackets
import ViveProofs.Parser.Family.Grammar.Sentence

/-! The complete lexical and offside derivation for a static
    declaration table. The capture comes from the production
    block reader, including the physical lines of its delimiters. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Vive.Surface (Token)
open Grammar (Closed Derives)
open Grammar.Layout (Brackets Spaced Valid vocabulary newline)

def Placed (g : Rules) (raw : List Token) :=
  ∃ ys last, Valid raw (ys ++ [newline last]) ∧ Derives g vocabulary (ref "static-header") ys

theorem Placed.complete (h : Placed g xs) :
    ∃ ys, Valid xs ys ∧ Derives g vocabulary (ref "static-header" ⋅ gap) ys := by
  obtain ⟨_,_,place,rule⟩ := h
  exact ⟨_,place,.seq rule line⟩

theorem Placed.angles (h : Placed g xs) (closed_ : Closed g) :
    ∃ ys last, Valid xs (ys ++ [newline last]) ∧ Grammar.Angles.Derives g vocabulary (ref "static-header") ys := by
  obtain ⟨_,_,place,rule⟩ := h
  exact ⟨_,_,place,Grammar.Angles.Derives.original closed_ rule⟩

theorem Placed.logical (h : Placed g xs) (closed_ : Closed g) :
    Grammar.Profile.logical.Derivation g (ref "static-header" ⋅ gap) xs := by
  obtain ⟨_,layout_,rule⟩ := h.complete
  exact ⟨_,layout_,Grammar.Angles.Derives.ofRaw closed_ (by decide)
    (Grammar.Layout.Template.carry rule (by intro; simp [Grammar.Layout.vocabulary,Grammar.Lexical.vocabulary]))⟩

theorem static_table (schema_ : StaticSchema g) (scan : Scanned path text n ts)
    (read : Whole (Header none) path ts f) (geo : Spaced ts.toList.dropLast) :
    ∃ p, Brackets.raw p = ts.toList.dropLast ∧ Written g p ∧ Brackets.Bounds p ∧
      Valid ts.toList.dropLast p.placed ∧ Derives g vocabulary (ref "static-header") (p.lead ++ p.wrapped) := by
  obtain ⟨t,h,end_⟩ := read
  rcases pieces schema_ (input scan) h with syntax_ | plain
  rotate_left
  · have exhausted : t.pos + 1 = t.tokens.size := by rw [h.span.1.tokens]; exact end_
    exact ((plain (NoOpening.done_ exhausted)).excludes geo).elim
  obtain ⟨p,form,partition⟩ := written (whole syntax_ end_)
  obtain ⟨sorted,unmarked⟩ := Grammar.Layout.scanned scan
  rw [←partition] at sorted unmarked geo ⊢
  have bounds_ := Brackets.bounds geo form.left form.right
  exact ⟨p,rfl,form,bounds_,bounds_.valid sorted unmarked,form.marked schema_ unmarked⟩

theorem static_placed (schema_ : StaticSchema g) (scan : Scanned path text n ts)
    (read : Whole (Header none) path ts f) (geo : Spaced ts.toList.dropLast) : Placed g ts.toList.dropLast := by
  obtain ⟨p,_,_,_,place,rule⟩ := static_table schema_ scan read geo
  exact ⟨_,p.right,place,rule⟩

theorem static_block (schema_ : StaticSchema g) (live : start < rows.size)
    (read : Vive.Surface.Frame.StaticBlock.read path rows start = .ok b) :
    ∃ ts, Block.Capture path rows start ts b.body.first ∧
      Scanned path (Block.source rows start b.body.first) (start+1) ts ∧ Whole (Header none) path ts b.family ∧
      (Spaced ts.toList.dropLast → Placed g ts.toList.dropLast) := by
  obtain ⟨ts,cap,header,_⟩ := (Block.read_iff live).mp read
  exact ⟨ts,cap,cap.scan live,header,static_placed schema_ (cap.scan live) header⟩

end Form

end ViveProofs.Parser.Family
