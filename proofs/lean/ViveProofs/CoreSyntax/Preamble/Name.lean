-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Preamble.Keyword

/-! Lexical selection of the qualified name between the leading
    keywords and a semicolon. Subsequent parsing checks the name
    and declarations according to the chosen grammar. -/
namespace ViveProofs.CoreSyntax.Preamble
open Text (Suffix)
open Vive.Surface.Preamble (qualified qualifiedName keyword following skip finish name? value)

open Grammar.Lexer (select Longest)

/-- Only a dot may bridge a gap in a qualified name. A gap consists
    of the mixed lexer's complete comment and whitespace spans. -/
inductive Spells : List Char → String → Bool → String → Prop where
  | stop (visible : (select true ';' rest).visible) (used : pre.isEmpty = false) :
      Spells (';'::rest) pre gap pre
  | letter (visible : (select true c rest).visible) (ok : qualified c)
      (join : gap = false ∨ c = '.' ∨ pre.back = '.')
      (next : Spells rest (pre.push c) false name) : Spells (c::rest) pre gap name
  | trivia (hidden : (select true c rest).visible = false)
      (span : Longest ((select true c rest).form true c) (c::rest) part after_)
      (next : Spells after_ pre true name) : Spells (c::rest) pre gap name

private theorem visible_name (seen : (select true c rest).visible) :
    Spells (c::rest) pre gap name ↔
      (c = ';' ∧ pre.isEmpty = false ∧ pre = name) ∨
      (qualified c ∧ (gap = false ∨ c = '.' ∨ pre.back = '.') ∧ Spells rest (pre.push c) false name) := by
  constructor
  · intro h
    cases h with
    | stop _ used => exact .inl ⟨rfl,used,rfl⟩
    | letter _ ok join next => exact .inr ⟨ok,join,next⟩
    | trivia no => rw [no] at seen; cases seen
  · rintro (⟨rfl,used,rfl⟩ | ⟨ok,join,next⟩)
    · exact .stop seen used
    · exact .letter seen ok join next

private theorem spelling_iff (h : Suffix s pos src) (pre : String) (gap : Bool) :
    qualifiedName s pos pre gap = some name ↔ Spells src pre gap name := by
  rw [qualifiedName]
  cases src with
  | nil =>
    rw [dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    constructor <;> intro bad <;> cases bad
  | cons c cs =>
    rw [dif_pos h.inside]
    have spec := Grammar.Lexer.leading_spec h true 1 1
    cases read : Vive.Surface.Lexer.leading s true pos 1 1 h.inside with
    | unfinished =>
      rw [read] at spec
      constructor
      · intro bad; cases bad
      intro bad
      cases bad with
      | stop seen => rw [spec.1] at seen; cases seen
      | letter seen => rw [spec.1] at seen; cases seen
      | trivia _ span => rw [spec.1] at span; exact (span.exists spec.2).elim
    | skip i l k =>
      rw [read] at spec
      obtain ⟨no,part,rest,span,eq⟩ := spec
      have after : Suffix s i.val rest := by
        rw [(Prod.mk.inj eq).1]
        rw [span.split] at h
        exact h.advance
      dsimp only
      rw [spelling_iff after]
      constructor
      · exact .trivia no span
      intro found
      cases found with
      | stop yes => rw [no] at yes; cases yes
      | letter yes => rw [no] at yes; cases yes
      | trivia _ got next => rwa [(span.unique got).2]
    | visible b =>
      rw [read] at spec
      have seen : (select true c cs).visible := by rw [spec.2]; repeat' first | split | rfl
      simp only [h.get,List.head?_cons,Option.getD_some,visible_name seen]
      by_cases semi : c = ';'
      · subst c
        have invalid : qualified ';' = false := by decide
        simp [invalid]
      · simp [semi,spelling_iff h.next_tail,or_assoc,and_assoc]
termination_by s.utf8ByteSize - pos
decreasing_by
  · have := i.property; have := h.inside; omega
  · exact Nat.sub_lt_sub_left h.inside (String.lt_next s ⟨pos⟩)

def Named (src : List Char) (name : String) := Spells src "" false name

theorem finish_iff (h : Suffix s i src) : finish s i = some name ↔ Named src name :=
  spelling_iff h "" false

def FrameWord (framed : Bool) (src rest : List Char) := if framed then Follow "frame" src rest else rest = src

def Keywords (framed : Bool) (src rest : List Char) :=
  ∃ start midway, Gap src start ∧ FrameWord framed start midway ∧ Follow "module" midway rest

def Header (framed : Bool) (src : List Char) (name : String) :=
  ∃ rest, Keywords framed src rest ∧ Named rest name

private theorem framed_spec (h : Suffix s i src) (framed : Bool) :
    Shift s (if framed then following s i "frame" else some i) (FrameWord framed src) := by
  cases framed
  · exact Shift.at_ h
  · exact following_spec h _

theorem name_iff (text : String) (framed : Bool) :
    name? text framed = some name ↔ Header framed text.toList name := by
  let start := fun i => if framed then following text i "frame" else some i
  let moduleWord := fun i => following text i "module"
  have first := (skip_spec (Suffix.start text)).chain start (fun _ _ h => framed_spec h framed)
  have both := first.chain moduleWord (fun _ _ h => following_spec h _)
  have equ := both.bind_iff (finish text) (fun _ _ h => finish_iff (name := name) h)
  have read : name? text framed = (skip text 0 >>= fun i => start i >>= fun j => moduleWord j >>= finish text) := by
    unfold name? start
    cases framed <;> rfl
  rw [read,←bind_assoc,←bind_assoc]
  change (((skip text 0).bind start).bind moduleWord).bind (finish text) = some name ↔ _
  rw [equ]
  unfold Header Keywords
  constructor
  · rintro ⟨rest,⟨midway,⟨start_,lead,frame⟩,word⟩,n⟩
    exact ⟨rest,⟨_,_,lead,frame,word⟩,n⟩
  · rintro ⟨rest,⟨start_,midway,lead,frame,word⟩,n⟩
    exact ⟨rest,⟨_,⟨_,lead,frame⟩,word⟩,n⟩

theorem Shift.none_iff (m : Shift text run rule) : run = none ↔ ¬∃ cs, rule cs := by
  constructor
  · rintro nil ⟨cs,h⟩
    obtain ⟨j,hit,_⟩ := m.complete cs h
    rw [nil] at hit; cases hit
  · intro no
    cases hit : run with
    | none => rfl
    | some j =>
      obtain ⟨cs,h,_⟩ := m.sound j hit
      exact (no ⟨cs,h⟩).elim

theorem Shift.some_iff (m : Shift text run rule) : run.isSome ↔ ∃ cs, rule cs := by
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨cs,v,_⟩ := m.sound j h
    exact ⟨cs,v⟩
  · rintro ⟨cs,h⟩
    obtain ⟨j,v,_⟩ := m.complete cs h
    exact ⟨j,v⟩

def ValueStart (src : List Char) :=
  (¬∃ cs, Gap src cs) ∨ ∃ rest, ∃ cs, Gap src cs ∧ Word "module" cs rest

theorem value_iff (text : String) : value text ↔ ValueStart text.toList := by
  have first := skip_spec (Suffix.start text)
  have word := first.chain (keyword text · "module") (fun _ _ h => keyword_spec h _)
  unfold ValueStart
  rw [←first.none_iff,←word.some_iff]
  unfold value
  cases skip text 0 <;> simp

end ViveProofs.CoreSyntax.Preamble
