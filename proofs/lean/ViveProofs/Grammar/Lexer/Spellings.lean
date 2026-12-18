-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Classes

/-! Source characters in a complete lexical-class spelling. Unquoted
    names and numeric operands use ASCII; quoted operands keep the
    whole delimited span through tokenization. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token Site lex)

def WordChar (c : Char) := Lexical.Initial c ∨ Digit none c ∨ c ∈ ['+', '-', '.']

instance (c : Char) : Decidable (WordChar c) := by unfold WordChar Lexical.Initial; infer_instance

def BareWord (text : String) := text.toList ≠ [] ∧ Run WordChar text.toList

inductive Quoted (text : String) : Prop
  | plain (eq : text.toList = c :: cs) (mark : Quote c) (body : ThroughQuote c cs)
  | binary (eq : text.toList = 'b' :: '"' :: cs) (body : ThroughQuote '"' cs)

private theorem digit_char (d : Digit pre c) : WordChar c := by
  rcases d with number | ⟨_,upper | lower⟩
  · have upper : c ≤ '9' := Nat.le_trans number.2 (by split <;> decide)
    exact .inr (.inl (.inl ⟨number.1, upper⟩))
  · exact .inl (.inl ⟨upper.1, Nat.le_trans upper.2 (by decide)⟩)
  · exact .inl (.inr (.inl ⟨lower.1, Nat.le_trans lower.2 (by decide)⟩))

theorem numeral_bare {text : String} (h : Numeral text.toList) : BareWord text := by
  refine ⟨?_,h.each digit_char (by decide) (by intro p; cases p <;> decide)⟩
  intro empty
  rw [empty] at h
  cases h; contradiction

private theorem subsequent_char (h : Lexical.Subsequent c hyphen) : WordChar c := by
  rcases h with letter | number | ⟨_,rfl⟩
  · exact .inl letter
  · exact .inr (.inl (.inl number))
  · decide

theorem name_bare (name : Lexical.Name text hyphen) : BareWord text := by
  rcases text with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · exact ⟨by simp, List.forall_mem_cons.mpr ⟨.inl name.1,fun d m => subsequent_char (name.2 d m)⟩⟩

theorem frame_tail_bare {t : Token} (h : Lexical.frameTail t) : BareWord t.text := by
  obtain ⟨nonempty,valid⟩ := (Lexical.frame_tail_iff t).mp h
  exact ⟨fun empty => nonempty (String.ext empty), fun c m => subsequent_char (valid c m)⟩

theorem float_bare (h : Lexical.Floating text) : BareWord text := by
  obtain ⟨_,_,eq,_⟩ := h.initial
  refine ⟨by rw [eq]; simp, ?_⟩
  intro c m
  rcases h.alphabet c m with d | mark
  · exact digit_char d
  · exact (by decide : ∀ x ∈ ['_', '.', 'e', 'E', '+', '-'], WordChar x) c mark

/-- Fragments carry punctuation. Core integer tables have their own
    word and big-endian byte spellings. Neither adds a frame operand class. -/
def OperandClass (kind : String) := kind ∉ ["FRAGMENT-TOKEN","TABLE-WORD","BE-QUOTED-BYTES"]

private theorem physical_form (h : Lexical.PhysicalName text) : BareWord text ∨ Quoted text := by
  rcases h with name | ⟨_,eq,body⟩
  · exact .inl (name_bare name)
  · exact .inr (.plain eq (by decide) body)

theorem class_form {t : Token} (word : OperandClass kind)
    (h : Lexical.vocabulary.token kind t) : BareWord t.text ∨ Quoted t.text := by
  simp [OperandClass] at word
  unfold Lexical.vocabulary at h
  dsimp only at h
  split at h
  · exact .inl (name_bare ((Lexical.ident_iff t).mp h).1)
  · exact .inl (numeral_bare ((Lexical.int_iff t).mp h))
  · exact .inl (float_bare ((Lexical.float_iff t).mp h))
  · obtain ⟨_,_,eq,body⟩ := (Lexical.string_iff t).mp h
    exact .inr (.plain eq (by decide) body.quoted)
  · obtain ⟨_,_,lit⟩ := (Lexical.byte_string_iff t).mp h
    cases lit with
    | text eq body => exact .inr (.plain eq (by decide) body.quoted)
    | binary eq body => exact .inr (.binary eq body.quoted)
  · simp at word
  · simp at word
  · exact physical_form ((Lexical.core_name_iff t).mp h)
  · exact .inl (name_bare ((Lexical.frame_name_iff t).mp h))
  · apply Or.inl
    rcases Bool.or_eq_true_iff.mp h with name | base
    · exact name_bare ((Lexical.name_iff _).mp (Bool.and_eq_true_iff.mp name).1)
    have bare {ks : List String} (hit : ks.contains t.text) (all : ∀ s ∈ ks, BareWord s) :=
      all _ (List.contains_iff_mem.mp hit)
    exact bare base (by unfold BareWord Run; decide)
  · exact physical_form (Lexical.physical_member ((Lexical.group_name_iff t).mp h).1)
  · simp at word
  · exact physical_form (Lexical.physical_member ((Lexical.group_tail_iff t).mp h).1)
  · contradiction

private theorem WordChar.route (piece : WordChar c) (all : Run WordChar (c :: rest)) : select c rest = .token := by
  have tail : prefixWidth rest = 0 := by
    apply Decidable.byContradiction
    intro hit
    exact (by decide : ¬WordChar '"') (all _ (List.mem_cons_of_mem c (prefix_quote hit)))
  let specials := ['\n',' ','\t','\r','#','/','"','`']
  have all : ∀ d ∈ specials, ¬ WordChar d := by decide
  have diff : ∀ d ∈ specials, c ≠ d := fun _ hit eq => all _ hit (eq ▸ piece)
  simp [specials] at diff
  simp [select, Quote, diff, tail]

private theorem WordChar.single (piece : WordChar c) : Lexeme [c] := by
  rcases piece with init | digit | mark
  · exact .name ⟨init,by simp⟩
  · exact .number (.integer (.decimal ⟨digit,.nil⟩))
  · exact .punctuation (.one ((by decide : ∀ x ∈ ['+', '-', '.'], x ∈ singles) _ mark))

/-- A sequence entirely in the unquoted alphabet has a scan with
    no skipped trivia and its pieces concatenate to the original text. -/
private theorem Scan.join (h : Scan path site xs result) (all : Run WordChar xs) :
    ∃ body : List Token, result = .ok (body ++ [(advance site xs).token "<eof>"]) ∧
      xs = body.flatMap (fun t => t.text.toList) := by
  induction h with
  | eof => exact ⟨[],rfl,rfl⟩
  | @reject c cs site miss =>
    have first := all _ (List.mem_cons_self ..)
    rw [first.route all] at miss
    exact (miss [c] cs rfl first.single).elim
  | @consume c cs piece rest site result best nonempty next ih =>
    have first := all _ (List.mem_cons_self ..)
    have suffix : Run WordChar rest := by
      rw [best.split] at all
      exact (List.forall_mem_append.mp all).2
    obtain ⟨body,ok,same⟩ := ih suffix
    refine ⟨site.token (String.mk piece) :: body,?_,?_⟩
    · rw [first.route all,ok,best.split,advance_append]
      rfl
    · rw [List.flatMap_cons,←same,best.split]
      rfl

def endToken (line : Nat) (text : String) := (advance (.atPosition line 1) text.toList).token "<eof>"

theorem BareWord.tokens (h : BareWord text) (path : String) (line : Nat) :
    ∃ body : List Token, lex path text line = .ok (body ++ [endToken line text]).toArray ∧ body ≠ [] ∧
      text.toList = body.flatMap (fun t => t.text.toList) := by
  obtain ⟨body,ok,parts⟩ := ((lex_iff (source := text) (line := line) (path := path)).mp rfl).join h.2
  have full : body ≠ [] := fun e => h.1 (by rw [parts,e]; rfl)
  exact ⟨body,lex_ok_iff.mpr (lex_iff.mp ok),full,parts⟩

theorem Quoted.tokens (q : Quoted text) (path : String) (line : Nat) :
    lex path text line = .ok #[(Site.atPosition line 1).token text,endToken line text] := by
  apply lex_ok_iff.mpr
  cases q with
  | plain eq mark tail =>
    rw [←List.append_nil text.toList,eq,Scan.quoted_iff mark tail,←eq]
    exact ⟨_,.eof,rfl⟩
  | binary eq tail =>
    rw [←List.append_nil text.toList,eq,Scan.binary_iff tail,←eq]
    exact ⟨_,.eof,rfl⟩

end ViveProofs.Grammar.Lexer
