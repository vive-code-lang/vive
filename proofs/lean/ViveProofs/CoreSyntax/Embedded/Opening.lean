-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Dispatch
import ViveProofs.Text.StripPrefix

/-! All three tokenized opening forms select the embedded path
    after arbitrary leading whitespace and at every Core separator. -/
namespace ViveProofs.CoreSyntax.Embedded
open Text (Suffix window width)
open Unicode (Sentence Word Ends Whitespace)
open Vive.Source.Braced (starts)

def Keyword (part : List Char) := ∃ c cs, part.dropWhile Char.isWhitespace = "surface".toList ++ c :: cs ∧ Whitespace c

private theorem space (c : Char) : c.isWhitespace ↔ Whitespace c := by
  simp [Char.isWhitespace,Whitespace,or_assoc]

private theorem starting (h : Suffix s i (xs ++ more)) : starts (window s i xs) ↔ Keyword xs := by
  unfold starts Keyword
  rw [h.trimLeft_window]
  have at_ := h.afterWhile Char.isWhitespace
  let part := xs.dropWhile Char.isWhitespace
  let start := i+width (xs.takeWhile Char.isWhitespace)
  let next := start+width "surface".toList
  have test {tail} : (window s start part).dropPrefix? "surface".toSubstring = some tail ↔
      ∃ rest, part = "surface".toList ++ rest ∧ tail = window s next rest := at_.dropPrefix_window _
  have resume {rest} (eq : part = "surface".toList ++ rest) : Suffix s next (rest ++ more) := by
    change Suffix s start (part ++ more) at at_
    rw [eq,List.append_assoc] at at_
    exact at_.advance
  change (match (window s start part).dropPrefix? "surface".toSubstring with
    | some r => !r.isEmpty && r.front.isWhitespace | none => false) = true ↔ _
  constructor
  · cases old : (window s start part).dropPrefix? "surface".toSubstring with
    | none => simp
    | some r =>
      obtain ⟨tail,src,rfl⟩ := test.mp old
      cases tail with
      | nil => simp [show (window s next []).isEmpty from Text.window_empty.mpr rfl]
      | cons c cs =>
        intro yes
        have space_ := (Bool.and_eq_true_iff.mp yes).2
        rw [(resume src).front_window] at space_
        exact ⟨_,_,src,(space _).mp space_⟩
  · rintro ⟨c,cs,src,ok⟩
    rw [test.mpr ⟨_,src,rfl⟩]
    have nonempty : (window s next (c::cs)).isEmpty = false := Bool.eq_false_iff.mpr (by simp)
    simp [nonempty,(resume src).front_window,(space _).mpr ok]

theorem starts_iff (h : File.Authored text r) : starts r.slice ↔ Keyword r.slice.toString.toList := by
  obtain ⟨tail,at_⟩ := h.spelling
  have slice : r.slice = window text r.slice.startPos.byteIdx r.slice.toString.toList := by
    unfold window
    have end_ : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + width r.slice.toString.toList := h.width
    rw [←end_,←h.source]
  have := starting at_
  rwa [←slice] at this

private theorem separator (w : Word mode src taken next) (hit : next = c :: cs) : Ends {} c := by
  induction w with
  | eof => contradiction
  | stop delim =>
    cases hit
    exact ⟨rfl,delim.2.imp_right (fun h => ⟨rfl,h.2⟩)⟩
  | char _ _ ih => exact ih hit

private theorem ordinary (h : Sentence src ws) (next : ws = t::tail) (l : t ≠ "(") (r : t ≠ ")") :
    ∃ c cs, src = c::cs ∧ (Whitespace c ∨ ¬Ends {} c) := by
  cases h with
  | eof | comment => contradiction
  | left | right => simp_all
  | gap sp => exact ⟨_,_,rfl,.inl sp⟩
  | word w => cases w with | char no => exact ⟨_,_,rfl,.inr no⟩

private theorem introduced (sentence : Sentence src ws) (words : ws = "surface" :: t :: tail)
    (left : t ≠ "(") (right : t ≠ ")") : Keyword src := by
  induction sentence with
  | eof | comment | left | right => simp at words
  | gap sp _ ih =>
    unfold Keyword
    rw [List.dropWhile_cons_of_pos ((space _).mpr sp)]
    exact ih words
  | word w next =>
    obtain ⟨mark,body⟩ := List.cons.inj words
    obtain ⟨c,cs,eq,ws | no⟩ := ordinary next body left right
    · have keyword := congrArg String.toList mark
      change _ :: _ = "surface".toList at keyword
      refine ⟨c,cs,?_,ws⟩
      rw [w.split,keyword,eq]
      rfl
    · exact (no (separator w eq)).elim

theorem Opening.starts (at_ : File.Authored text r) (op : Opening (Vive.Source.lineTokens r.slice) mode dest) :
    Vive.Source.Braced.starts r.slice := by
  have lex := (at_.words _).mp rfl
  generalize Vive.Source.lineTokens r.slice = words at op lex
  rw [starts_iff at_]
  cases op <;> exact introduced lex rfl (by decide) (by decide)

private theorem Opening.unique (a : Opening words m d) (b : Opening words n e) : m = n ∧ d = e := by
  generalize eq : words = other at b
  cases a <;> cases b <;> simp_all

/-- The complete source-level dispatch on any correctly tokenized
    opener. The output identifies both the body and the cursor from
    which the file reader resumes. -/
theorem body_iff (at_ : File.Authored text first) (ctx : Vive.Source.Bodies.Context) (s : Vive.Source.Bodies.State)
    (cur : s.blocks.current = some d) (proc : d.procedure.isSome) (empty : d.body.isEmpty)
    (physical : ¬d.isTypedAssembly) (lex : Sentence first.slice.toString.toList words) (op : Opening words mode dest) :
    ctx.step first s = .ok (t,skip) ↔ ∃ src last code, Suffix text first.after.byte src ∧ Capture first src mode last code ∧
      Payload ctx first last s d mode dest code t ∧ first.after.advance skip = last.after := by
  rw [←(at_.words words).mpr lex] at op
  rw [step_iff at_ ctx s d cur proc empty physical (op.starts at_)]
  constructor
  · rintro ⟨src,start,_,_,last,code,intro_,rest⟩
    obtain ⟨rfl,rfl⟩ := op.unique intro_
    exact ⟨src,last,code,start,rest⟩
  · rintro ⟨src,last,code,start,rest⟩
    exact ⟨src,start,mode,dest,last,code,op,rest⟩

end ViveProofs.CoreSyntax.Embedded
