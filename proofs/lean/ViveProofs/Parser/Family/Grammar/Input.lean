-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Parser.Family.Bindings
import ViveProofs.Parser.Application.Trail
import ViveProofs.Parser.Path.Syntax
import ViveProofs.Text.Suffix

/-! A prebound code symbol can occur in a substituted token, while
    an authored group and member are separate tokens. Every authored
    literal belongs to its corresponding numeric or byte class. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Grammar
open Grammar.Lexer (Lexeme)
open Grammar.Lexical (vocabulary)

namespace Form

open ViveProofs.Text ViveProofs.Grammar.Lexer Vive.Surface.Lexer in
private theorem whole_quote (tail : List Char) (atom : Lexeme ('`' :: tail)) :
    ¬Frame.Family.followsQuote (String.mk ('`' :: tail)) := by
  let s := String.mk ('`' :: tail)
  have mark : Quote '`' := by decide
  have body := (Lexeme.quote_tail mark).mp atom
  have begin_ : Text.Suffix s 0 ('`' :: tail) := Text.Suffix.start s
  have start := begin_.forward mark.ascii
  have spec := quoteEnd_spec mark (Offset.first 0) start 1 1 false
  change ¬Frame.Family.followsQuote s
  unfold Frame.Family.followsQuote
  cases hit : quoteEnd s (ascii '`') (Offset.first 0) 1 false with
  | none => simp
  | some out =>
    rw [hit] at spec
    obtain ⟨tokens,rest,maximal,offset⟩ := spec
    obtain ⟨rfl,_⟩ := maximal.unique (by simpa using body.longest mark [])
    have eq := congrArg Prod.fst offset
    change out.1.val = 1 + width tokens at eq
    simp [eq,s]
    change width ('`' :: tokens) ≤ _
    simp [mark.ascii.size]

/-- The scanner leaves field, member and index delimiters separate from
    an authored identifier. Only a bound cell can already contain them. -/
private theorem notPath {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList) :
    ¬Frame.Family.pathCell word true := by
  intro hit
  simp only [Frame.Family.pathCell,Frame.Family.compoundCell,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true] at hit
  obtain ⟨hit,unquoted⟩ := hit
  have single : ¬ ((word.front == '`') = true ∧ Frame.Family.followsQuote word) := by
    rintro ⟨front,more⟩
    rcases atom with rfl | atom
    · contradiction
    rcases word with ⟨_ | ⟨c,cs⟩⟩
    · contradiction
    have eq : c = '`' := beq_iff_eq.mp front
    subst c
    exact whole_quote cs atom more
  have first := (hit.1.resolve_right single).resolve_right (private_inaccessible atom)
  rcases atom with rfl | atom
  · contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  have start : Text.Suffix (String.mk (c::cs)) 0 (c::cs) := Text.Suffix.start _
  rw [start.byte,Grammar.Lexer.lead_letter] at first
  have n : Lexical.Name (String.mk (c::cs)) := atom.as_name first (by
    simpa [start.byte,Grammar.Lexer.bytePrefix_zero start] using unquoted)
  obtain ⟨x,mem,mark⟩ := (Text.any_iff ..).mp hit.2
  simp only [Bool.or_eq_true,beq_iff_eq] at mark
  rcases mark with (rfl | rfl) | rfl <;>
    exact n.excludes (by unfold Lexical.Subsequent Lexical.Initial; decide) mem

open Grammar.Lexer in
private theorem closeQuote (h : QuoteTail q esc cs) : cs.getLast? = some q := by
  induction h <;> simp [List.getLast?_cons, *]

open Grammar.Lexer in
private theorem closingMark (h : Lexeme (c :: tail)) (mark : z = ']' ∨ z = ')')
    (last : (c :: tail).getLast? = some z) : c.isDigit ∨ (c = z ∧ tail = []) := by
  cases h with
  | name n =>
    have mem := List.mem_of_getLast? last
    have no : ¬Grammar.Lexical.Subsequent z false := by
      rcases mark with rfl | rfl <;> unfold Lexical.Subsequent Lexical.Initial <;> decide
    exact (n.excludes no mem).elim
  | number n =>
    left
    simpa [Char.isDigit,Digit] using n.first
  | binary body =>
    cases body <;> rename_i body <;>
      rcases mark with rfl | rfl <;> simp [List.getLast?_cons,closeQuote body] at last
  | quoted q body =>
    rcases q with rfl | rfl <;> rcases mark with rfl | rfl <;>
      simp [List.getLast?_cons,closeQuote body] at last
  | punctuation p =>
    cases p with
    | one => exact .inr ⟨Option.some.inj last,rfl⟩
    | two hit =>
      have no : ∀ pair ∈ doubles, ¬(pair.2 = ']' ∨ pair.2 = ')') := by decide +kernel
      simp [List.getLast?_cons] at last
      subst z
      exact (no _ hit mark).elim
    | three _ => rcases mark with rfl | rfl <;> simp [List.getLast?_cons] at last
    | inclusive => rcases mark with rfl | rfl <;> contradiction

/-- The physical scanner keeps closing delimiters separate. A whole
    typed integer can reach the cell reader only through substitution. -/
private theorem digitStart {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList)
    (num : NumberOrGroup word) : word.front.isDigit := by
  have absent := Applications.noNegativeCell word atom
  simp only [NumberOrGroup,absent,Bool.false_eq_true,or_false] at num
  rcases num with digit | group
  · exact digit
  have mark : word.back = ']' ∨ word.back = ')' := group.imp And.right And.left
  rcases atom with rfl | atom
  · rcases mark with h | h <;> contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · rcases mark with h | h <;> contradiction
  have last : (c::cs).getLast? = some (String.mk (c::cs)).back := by
    rw [Text.lastChar]; simp [List.getLast?_cons]
  rcases closingMark atom mark last with digit | ⟨eq,rfl⟩
  · exact digit
  rcases (eq.symm ▸ mark) with rfl | rfl
  · rcases group with ⟨h,_⟩ | ⟨h,_⟩ <;> contradiction
  · rcases group with ⟨h,_⟩ | ⟨_, h | ⟨n,h⟩⟩
    · contradiction
    · contradiction
    · have absent : Frame.primitiveCell? ")" = none := by decide
      have found := (primitive_iff ..).mpr h
      rw [absent] at found
      contradiction

private theorem physical {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList)
    (name : Frame.placeWord word) : Lexical.PhysicalName word := by
  simp [Frame.placeWord,Frame.quotedName,Frame.placeName,private_inaccessible atom] at name
  rcases name with id | ⟨quote,_⟩
  · exact .inl (Grammar.Lexer.name_hyphen ((Grammar.Lexical.name_iff _).mp id))
  rcases atom with rfl | lit
  · contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  change c = '`' at quote
  subst c
  exact .inr ⟨cs,rfl,(Lexeme.quote_tail (by decide)).mp lit⟩

structure Atom (t : Token) : Prop where
  separate : ¬Frame.Family.pathCell t.text true
  name : Frame.Family.placeCell t.text → vocabulary.token "CORE-NAME" t
  number : NumberOrGroup t.text → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

structure Input (s : Cursor) : Prop where
  at_ : ∀ {t : Cursor}, t.tokens = s.tokens → Atom (token t)

theorem Input.span (h : Input s) (move : Span s t) : Input t :=
  ⟨fun eq => h.at_ (eq.trans move.tokens)⟩

theorem Input.advance (h : Input s) : Input (advance s) := h.span .advance

theorem Input.labels (input : Input s) : LabelStream s.tokens := by
  intro t eq label
  have id := label.physical
  by_cases name : Frame.placeWord (token t).text
  · exact (input.at_ eq).name (by simp [Frame.Family.placeCell,name])
  have plain : ¬Vive.Identifier.privateName (token t).text ∧ (token t).text.front ≠ '`' := by
    simp [Frame.placeWord,Frame.quotedName,Frame.placeName,Frame.privateName] at name
    have written := Bool.eq_false_iff.mp name.1.2
    refine ⟨written,?_⟩
    intro quote
    have value := (Grammar.Lexical.name_iff _ _).mpr id
    simp [operandName_self _ written,Token.unquoted,quote,name.2 quote] at value
  apply (Lexical.core_name_iff _).mpr
  left
  simpa [CatalogLabel,operandName_self _ plain.1,Token.unquoted,plain.2] using id

theorem input (h : Scanned path row lineNum ts) : Input {path,tokens:=ts} := by
  have got := Grammar.Lexer.lex_located (scanned_iff.mpr h)
  refine ⟨?_⟩
  intro s eq
  have same : s.tokens = ts := eq
  have terminal := h.terminal
  have mem : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ terminal)
  have atom := got.member mem
  refine ⟨notPath atom,?_,?_⟩
  · intro key
    apply (Lexical.core_name_iff _).mpr
    apply physical atom
    simpa [Frame.Family.placeCell,notPath atom] using key
  · exact fun num => Applications.Numbers.located got _ mem (.inl (digitStart atom num))

end Form

end ViveProofs.Parser.Family
