-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Written
import ViveProofs.CoreSyntax.Ebnf.Segments

/-! A header may contain words made of several EBNF terminals,
    followed by a signature whose clause terminals span several
    words. The source grouping is retained on both sides. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Grammar.Rule (ref)
open Types (Each)
open Vive.Source (Signature)

def atoms (words : List String) := words.map fun w => [w]

theorem Written.whole (p : Packed g shape s) : Written g shape [s] := by
  obtain ⟨ws,h,text⟩ := p
  exact ⟨[ws],.cons (.inl text.symm) .nil,by simpa using h⟩

theorem atoms_spec (xs : List String) : Each Spells xs (atoms xs) ∧ (atoms xs).flatten = xs := by
  induction xs with
  | nil => exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    exact ⟨.cons (.inl (pack_one _)) ih.1,congrArg (x :: ·) ih.2⟩

theorem Written.ofWords (a : Accepts g shape words) : Written g shape words := by
  obtain ⟨spell,original⟩ := atoms_spec words
  exact ⟨_,spell,original.symm ▸ a⟩

private theorem lexical (h : vocabulary.token k w) : clauses.token k [w] := by
  by_cases a : k = "TYPED-SLOTS"; · subst k; contradiction
  by_cases b : k = "LIVE-NAMES"; · subst k; contradiction
  exact (Grouped.singleton a b).mpr ⟨_,rfl,h⟩

theorem grouped (a : Accepts g shape ws) : Grouped g shape (atoms ws) := by
  induction a with
  | literal h => cases eq_of_beq h; exact .literal (beq_self_eq_true _)
  | token h => exact .token (lexical h)
  | ref found _ ih => exact .ref found ih
  | seq _ _ x y => simpa [atoms] using Grammar.Derives.seq x y
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | absent => exact .absent
  | present _ ih => exact .present ih
  | nil => exact .nil
  | more _ _ x xs => simpa [atoms] using Grammar.Derives.more x xs

def Framed (g : Rules) (r : Rule) (source : List String) (frame : Signature) :=
  ∃ before blocks, ∃ s : Segments, source = before ++ s.words ∧ Each Spells before blocks ∧
    s.canonical ∧ s.Forms frame ∧ Grouped g r (atoms blocks.flatten ++ s.groups)

theorem framed (w : Written g start before) (h : Header.Frame body frame) (args : MethodRules g)
    (grant : Grammar.Grants g name (.seq start (ref "storage-signature"))) :
    Framed g (ref name) (before ++ body) frame := by
  obtain ⟨blocks,spell,term⟩ := w
  obtain ⟨s,canon,form,rfl⟩ := Segments.frame_iff.mp h
  exact ⟨before,blocks,s,rfl,spell,canon,form,grant clauses (.seq (grouped term) ((args.form s).mpr ⟨frame,form⟩))⟩

end ViveProofs.CoreSyntax.Ebnf
