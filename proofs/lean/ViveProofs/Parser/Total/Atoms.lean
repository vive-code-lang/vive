-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Bodies

/-! Finiteness of primary forms, suffix chains and membership lists
    when their recursive value and block reads are defined. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

theorem After.primary (term : Terminal base.tokens) (reads : Readers (Parser.advance base))
    (tok flag word) : After base (Vive.Surface.Parser.primary tok flag word) := by
  have inside : Terminal (Parser.advance base).tokens := term
  have e := reads.value 1 (by decide)
  have x := reads.value 12 (by decide)
  have b := reads.body
  rw [Vive.Surface.Parser.primary.eq_def]
  split
  case h_10 =>
    split
    · resolve After.number
    split
    · resolve After.number
    split
    · resolve After.number
    apply namedStart
    intro _
    resolve After.application, After.recordCall
  all_goals resolve leading, After.arms

theorem After.membership (term : Terminal base.tokens) (reads : Readers base)
    (tok lhs) : After base (Vive.Surface.Parser.membership tok lhs) := by
  have val := reads.value 5 (by decide)
  rw [Vive.Surface.Parser.membership]
  resolve

/-- An operator selected by the spelling of a live token consumes
    that token before the loop begins its next iteration. -/
private theorem Shortens.select (word : String) (yes no : Token → Parse (ForInStep β)) (live : word ≠ "<eof>")
    (eat : ∀ tok, Consumes (yes tok)) (other : Shortens (peek >>= no)) :
    Shortens (peek >>= fun tok => if tok.text == word then yes tok else no tok) := by
  intro s a t term h
  simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left'] at h
  split at h
  · rename_i mark
    exact term.smaller (by rwa [beq_iff_eq.mp mark]) (eat _ _ _ _ h)
  · exact other s a t term ((reads_bind ..).mpr ⟨_,_,reads_peek.mpr ⟨rfl,rfl⟩,h⟩)

theorem After.postfix (term : Terminal base.tokens) (reads : Readers base)
    (logical value) : After base (Vive.Surface.Parser.postfix logical value) := by
  have val := reads.value 1 (by decide)
  rw [Vive.Surface.Parser.postfix]
  resolve Shortens.select, Consumes.first

end ViveProofs.Parser.Total
