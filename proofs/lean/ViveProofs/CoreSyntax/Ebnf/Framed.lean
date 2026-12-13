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

theorem Written.authority (a : Option Bool) : Written g MethodRules.authority (Header.authorityWords a) := by
  cases a with
  | none => exact Written.absent
  | some b =>
    cases b
    · exact (Written.lit "!{}").right.present
    · exact (Written.lit "!{spawn}").left.present

private theorem lexical (h : vocabulary.token k w) : clauses.token k [w] := by
  by_cases a : k = "TYPED-SLOTS"; · subst k; contradiction
  by_cases b : k = "LIVE-NAMES"; · subst k; contradiction
  by_cases c : k = "GROUPED-SLOTS"; · subst k; contradiction
  exact (Grouped.singleton a b c).mpr ⟨_,rfl,h⟩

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
