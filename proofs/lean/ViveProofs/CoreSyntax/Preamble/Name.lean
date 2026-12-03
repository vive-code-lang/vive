-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Preamble.Keyword

/-! Lexical selection of the qualified name between the leading
    keywords and a semicolon. Subsequent parsing checks the name
    and declarations according to the chosen grammar. -/
namespace ViveProofs.CoreSyntax.Preamble
open Text (Suffix window width)
open Vive.Surface.Preamble (tail qualified keyword following skip finish name? value)

private theorem semi_iff (h : Suffix s i src) : (tail s i).front = ';' ↔ src.head? = some ';' := by
  change s.get ⟨i⟩ = ';' ↔ _
  rw [h.get]
  cases src with
  | nil => decide
  | cons => simp

def Named (src : List Char) (name : String) :=
  let spelling := src.takeWhile qualified
  spelling ≠ [] ∧ String.mk spelling = name ∧ ∃ end_, Gap (src.dropWhile qualified) end_ ∧ end_.head? = some ';'

theorem finish_iff (h : Suffix s i src) : finish s i = some name ↔ Named src name := by
  let word := src.takeWhile qualified
  let rest := src.dropWhile qualified
  have text : Suffix s i (word ++ rest) := by simpa [word,rest] using h
  have next := text.advance
  unfold finish Named
  rw [take h]
  let part := window s i word
  change (if part.isEmpty then none else (skip s (i+width word)).bind (fun j =>
    if (tail s j).front == ';' then some part.toString else none)) = some name ↔
      word ≠ [] ∧ String.mk word = name ∧ ∃ end_, Gap rest end_ ∧ end_.head? = some ';'
  have e : part.isEmpty ↔ word = [] := Text.window_empty
  have eq : part.toString = String.mk word := text.window_string
  by_cases empty : word = []
  · simp [e.mpr empty,empty]
  · have last (j : Nat) (cs : List Char) (after : Suffix s j cs) :
        (if (tail s j).front == ';' then some part.toString else none) = some name ↔
          cs.head? = some ';' ∧ String.mk word = name := by
      simp [eq,semi_iff after]
    rw [if_neg (mt e.mp empty), (skip_spec next).bind_iff _ last]
    exact ⟨fun ⟨t,g,semi,n⟩ => ⟨empty,n,t,g,semi⟩,fun ⟨_,n,t,g,semi⟩ => ⟨t,g,semi,n⟩⟩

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
