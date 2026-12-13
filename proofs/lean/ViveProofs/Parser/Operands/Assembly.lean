-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Spellings
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Operands.Rendering

/-! Reading a complete lexical-class spelling as a compound argument. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open Grammar.Lexer (WordChar Run BareWord Quoted Quote endToken)

/-- A separator starts outside the unquoted operand alphabet and the
    two quote delimiters. Comma, parentheses and brackets qualify. -/
def Delimiter (text : String) := match text.toList with
  | [] => False
  | c :: _ => ¬ WordChar c ∧ ¬ Quote c

instance (s : String) : Decidable (Delimiter s) := by unfold Delimiter; split <;> infer_instance

private def Fragment (text : String) := Run WordChar text.toList ∨ Quoted text

private theorem distinct (f : Fragment text) (d : Delimiter name) : text ≠ name := by
  rintro rfl
  unfold Delimiter at d
  rcases f with bare | quoted
  · cases eq : text.toList with
    | nil => rw [eq] at d; contradiction
    | cons c cs =>
      rw [eq] at bare d
      exact d.1 (bare _ (List.mem_cons_self ..))
  · cases quoted with
    | plain eq quote _ => rw [eq] at d; exact d.2 quote
    | binary eq _ => rw [eq] at d; exact d.1 (by decide)

private theorem ordinary (delims : ∀ d ∈ stops, Delimiter d) (t : Token) (f : Fragment t.text) :
    ¬Stop stops [] t ∧ shift [] t.text = some [] := by
  constructor
  · rintro (⟨_,end_⟩ | eof)
    · exact distinct f (delims _ end_) rfl
    · exact distinct f (by decide : Delimiter "<eof>") eof
  · let special := ["(", "[", "<", ">>", ">", ")", "]"]
    have all : ∀ d ∈ special, Delimiter d := by decide
    have other : ∀ d ∈ special, t.text ≠ d := fun _ h => distinct f (all _ h)
    simp [special] at other
    simp [shift, other]

private theorem passes (delims : ∀ d ∈ stops, Delimiter d) (all : ∀ t ∈ values, Fragment t.text) :
    Walk stops [] values [] := by
  induction values with
  | nil => exact .empty
  | cons t _ ih =>
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp all
    obtain ⟨read,move⟩ := ordinary delims t h
    exact .next read move (ih k)

private theorem unchanged {t : Token} (h : Run WordChar t.text.toList) : spelling t = t.text.toList := by
  unfold spelling
  split
  · rename_i quote
    rw [List.head?_eq_getElem?] at quote
    exact ((by decide : ¬ WordChar '`') (h _ (List.mem_of_getElem? quote))).elim
  · rfl

private theorem plain_text (bare : BareWord text) (eq : text.toList = body.flatMap (fun t : Token => t.text.toList)) :
    (∀ t ∈ body, Fragment t.text) ∧ render body = text := by
  have raw (t : Token) (mem : t ∈ body) : Run WordChar t.text.toList := by
    intro c inside
    apply bare.2 c
    rw [eq]
    exact List.mem_flatMap.mpr ⟨t,mem,inside⟩
  refine ⟨fun t m => .inl (raw t m), ?_⟩
  apply String.ext
  change (render body).toList = text.toList
  rw [render_eq,eq]
  apply congrArg List.flatten
  exact List.map_inj_left.mpr (fun t m => unchanged (raw t m))

private theorem read_fragments (delims : ∀ d ∈ stops, Delimiter d)
    (pieces : ∀ w ∈ body, Fragment w.text) (live : body ≠ []) (eof : Token) (mark : eof.text = "<eof>") :
    let tokens := (body ++ [eof]).toArray
    Reads (Frame.parseWord stops) {path,tokens} (render body) {path,tokens,pos := tokens.size-1} := by
  apply Word.reads
  refine ⟨body,eof,[],rfl,⟨live,passes delims pieces,.inr mark⟩,rfl,?_⟩
  simp [forward]

/-- Compound assembly recovers every complete spelling. Hyphenated
    names may consist of several scanner tokens. A backtick-delimited
    symbol contributes its enclosed text. -/
theorem assemble (t : Token) (h : BareWord t.text ∨ Quoted t.text) (delims : ∀ d ∈ stops, Delimiter d)
    (path : String) (line : Nat) :
    ∃ tokens, lexMixed path t.text line = .ok tokens ∧
      Reads (Frame.parseWord stops) {path,tokens} (Frame.symbolText t) {path,tokens,pos := tokens.size-1} := by
  let eof := endToken line t.text
  rcases h with bare | quoted
  · obtain ⟨body,raw,live,eq⟩ := bare.tokens path line
    obtain ⟨pieces,out⟩ := plain_text bare eq
    have identity : Frame.symbolText t = t.text := String.ext ((symbol_eq t).trans (unchanged bare.2))
    have parsed := read_fragments (path := path) delims pieces live eof rfl
    rw [out, ←identity] at parsed
    exact ⟨_,raw,parsed⟩
  · let first := (Site.atPosition line 1).token t.text
    have pieces : ∀ w ∈ [first], Fragment w.text := by simp; exact .inr quoted
    have parsed := read_fragments (path := path) delims pieces (by simp) eof rfl
    have out : render [first] = Frame.symbolText t := by
      apply String.ext
      change (render [first]).toList = (Frame.symbolText t).toList
      rw [render_eq, symbol_eq]
      simp [spelling, first, Site.token]
    rw [out] at parsed
    exact ⟨_,quoted.tokens path line,parsed⟩

/-- The operand reader recovers a complete name or literal up to EOF. -/
theorem class_word {t : Token} (word : kind ≠ "FRAGMENT-TOKEN")
    (h : Grammar.Lexical.vocabulary.token kind t) (path : String) (line : Nat) :
    ∃ tokens, lexMixed path t.text line = .ok tokens ∧
      Reads (Frame.parseWord [",",")"]) {path,tokens} (Frame.symbolText t) {path,tokens,pos := tokens.size-1} :=
  assemble t (Grammar.Lexer.class_form word h) (by decide) path line

end ViveProofs.Parser.Operands
