-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Bodies

/-! Finiteness of primary forms, suffix chains and membership lists
    when their recursive value and block reads are defined. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

private theorem After.literalHead (tok : Token) (flag : Bool)
    (allowed : tok.text.front.isDigit ∨ tok.text = "true" ∨ tok.text = "false") :
    After base (Vive.Surface.Parser.primary tok flag tok.text) := by
  rcases allowed with digit | word | word
  · rw [Vive.Surface.Parser.primary] <;> try solve | intro h; rw [h] at digit; contradiction
    simp only [digit,↓reduceIte]
    resolve After.number
  all_goals rw [word,Vive.Surface.Parser.primary]; preserves

private theorem After.rangeSource (term : Terminal base.tokens) : After base Vive.Surface.Parser.rangeSource := by
  unfold Vive.Surface.Parser.rangeSource
  resolve After.repeatedEnd, term.last

private theorem After.argument (term : Terminal base.tokens) (reads : Readers base) (flag) : After base (Vive.Surface.Parser.argument flag) := by
  have e := reads.value 1 (by decide)
  rw [Vive.Surface.Parser.argument]
  unfold Vive.Surface.Parser.actualValue
  apply After.bind _ _ After.get
  intro _
  split
  · have tail : ∀ n, After base (Vive.Surface.dottedFields Vive.Surface.Parser.fieldLabel n) := by
      intro n
      unfold Vive.Surface.dottedFields Vive.Surface.Parser.fieldLabel
      resolve After.repeatedEnd, term.last
    have label : After base (Vive.Surface.Parser.fieldLabel Vive.Surface.Token.operandName) := by
      unfold Vive.Surface.Parser.fieldLabel
      resolve term.last
    unfold Vive.Surface.Parser.operandLabel
    resolve label, tail, e
  apply After.bind _ _ After.peek
  intro start
  split
  · apply After.bind _ _ After.take
    intro gap
    apply After.bind _ _ After.peek
    intro next
    simp only [pure_bind]
    split
    · exact After.pure _
    split
    · unfold Vive.Surface.Parser.projectedArgument
      resolve After.rangeSource
    · apply After.bind _ _ (After.accept "-")
      intro neg
      apply After.bind _ _ After.peek
      intro tok
      by_cases valid : (tok.text.front.isDigit || (!neg && (tok.text == "true" || tok.text == "false"))) = true
      · simp only [valid, ↓reduceIte, pure_bind]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at valid
        have h := literalHead tok flag (base:=base) (valid.imp_right And.right)
        exact After.bind _ _ h (fun _ => After.pure _)
      · simp only [valid, ↓reduceIte]
        intro s hs
        exact (After.syntaxError tok _ s hs).bind (fun _ _ read => by simp at read)
  · resolve e

private theorem After.brackets (term : Terminal base.tokens) (val : After (Parser.advance base) (expression 1)) :
    After base (Vive.Surface.Parser.brackets expression) := by
  have inside : Terminal (Parser.advance base).tokens := term
  unfold Vive.Surface.Parser.brackets
  apply After.consumed _ _ After.take Consumes.take
  intro opening
  apply After.bind
  · apply After.repeated
    · intro xs
      resolve val
    · intro xs s a t term run
      rcases (accept_bind ..).mp run with ⟨_,read⟩ | ⟨_,read⟩
      · cases read
      simp only [Bool.not_false,↓reduceIte,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left'] at read
      by_cases end_ : (token s).text = "<eof>"
      · simp [end_, reads_bind] at read
      · simp [end_, reads_bind, and_assoc,exists_and_left] at read
        obtain ⟨e,u,step,comma,_⟩ := read
        apply term.smaller end_
        have span := consumes_expression 1 _ _ _ step
        rcases comma with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact span
        · exact span.trans .advance
    · exact inside
  · intro items; exact After.pure _

theorem After.primary (term : Terminal base.tokens) (reads : Readers (Parser.advance base))
    (tok flag word) : After base (Vive.Surface.Parser.primary tok flag word) := by
  have inside : Terminal (Parser.advance base).tokens := term
  have e := reads.value 1 (by decide)
  have x := reads.value 12 (by decide)
  have b := reads.body
  rw [Vive.Surface.Parser.primary.eq_def]
  unfold Vive.Surface.Parser.arguments Vive.Surface.Parser.commaList
  split
  all_goals try solve | resolve leading, After.arms, After.argument, forward.argument, After.brackets
  split
  · resolve After.number
  split
  · resolve After.number
  split
  · resolve After.number
  apply namedStart
  intro _
  resolve After.application, After.recordCall, After.argument, forward.argument

private theorem After.literal? (tok : Token) : After base (openedLiteral? tok) := by
  unfold openedLiteral?
  apply After.bind _ _ After.get
  intro _
  split <;> preserves advances_useMember

private theorem After.setMember (tok : Token) : After base (Vive.Surface.Parser.setMember tok) := by
  unfold Vive.Surface.Parser.setMember
  preserves After.literal?, After.number, Option.forall, and_self

theorem After.membership (term : Terminal base.tokens) (reads : Readers base)
    (tok lhs) : After base (Vive.Surface.Parser.membership tok lhs) := by
  have val := reads.value 5 (by decide)
  rw [Vive.Surface.Parser.membership]
  resolve After.setMember, advances_setMember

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
  unfold Vive.Surface.Parser.subscript Vive.Surface.Parser.windowPrefix? Vive.Surface.Parser.selectMember Vive.Surface.Parser.arguments Vive.Surface.Parser.commaList
  resolve seqLeft_eq_bind, Option.forall, and_self, Shortens.select, Consumes.first, After.application, After.recordCall, After.argument, forward.argument, advances_recordCall, advances_application

end ViveProofs.Parser.Total
