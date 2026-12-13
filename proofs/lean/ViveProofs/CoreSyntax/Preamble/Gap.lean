-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Preamble
import ViveProofs.Grammar.Lexer.Leading

/-! Before selecting a module format, traverse the same maximal
    whitespace and comment spans as the mixed token reader. Stop
    immediately before the first visible token or at EOF. -/
namespace ViveProofs.CoreSyntax.Preamble
open Text (Suffix width)
open Grammar.Lexer (select Longest Missing)
open Vive.Surface.Preamble (skip)

inductive Gap : List Char → List Char → Prop where
  | eof : Gap [] []
  | visible (h : (select true c cs).visible) : Gap (c::cs) (c::cs)
  | move (no : (select true c cs).visible = false)
      (span : Longest ((select true c cs).form true c) (c::cs) part rest) (next : Gap rest out) :
      Gap (c::cs) out

private theorem live (h : (select true c cs).visible) : Gap (c::cs) tail ↔ tail = c::cs := by
  constructor
  · intro g
    cases g with
    | visible => rfl
    | move no => rw [no] at h; cases h
  · rintro rfl; exact .visible h

private theorem move (no : (select true c cs).visible = false)
    (span : Longest ((select true c cs).form true c) (c::cs) part rest) : Gap (c::cs) out ↔ Gap rest out := by
  constructor
  · intro g
    cases g with
    | visible yes => rw [no] at yes; cases yes
    | move _ seen next => rwa [(span.unique seen).2]
  · exact .move no span

/-- Relate a scanner's optional byte endpoint to its admissible
    scalar suffix. Bind subsequent readers at that exact suffix. -/
structure Shift (text : String) (scan : Option Nat) (rule : List Char → Prop) : Prop where
  sound : ∀ j, scan = some j → ∃ rest, rule rest ∧ Suffix text j rest
  complete : ∀ rest, rule rest → ∃ j, scan = some j ∧ Suffix text j rest

theorem Shift.at_ (at_ : Suffix text i rest) : Shift text (some i) (· = rest) :=
  ⟨fun _ eq => ⟨rest,rfl,(Option.some.inj eq) ▸ at_⟩,fun _ eq => ⟨i,rfl,eq.symm ▸ at_⟩⟩

theorem Shift.transfer (m : Shift text run rule) (conv : ∀ rest, other rest ↔ rule rest) : Shift text run other := by
  constructor
  · intro j hit
    obtain ⟨r,h,pos⟩ := m.sound j hit
    exact ⟨r,(conv _).mpr h,pos⟩
  · exact fun r h => m.complete r ((conv _).mp h)

theorem Shift.bind_iff {ok : List Char → Prop} (m : Shift text run rule) (f : Nat → Option α)
    (read : ∀ j cs, Suffix text j cs → (f j = some x ↔ ok cs)) :
    run.bind f = some x ↔ ∃ rest, rule rest ∧ ok rest := by
  constructor
  · intro e
    cases hit : run with
    | none => rw [hit] at e; cases e
    | some j =>
      obtain ⟨cs,h,pos⟩ := m.sound j hit
      rw [hit] at e
      exact ⟨cs,h,(read _ _ pos).mp e⟩
  · rintro ⟨cs,h,yes⟩
    obtain ⟨j,hit,pos⟩ := m.complete cs h
    rw [hit]
    exact (read _ _ pos).mpr yes

theorem Shift.chain {next : List Char → List Char → Prop} (m : Shift text run rule) (f : Nat → Option Nat)
    (step : ∀ j cs, Suffix text j cs → Shift text (f j) (next cs)) :
    Shift text (run.bind f) (fun out => ∃ rest, rule rest ∧ next rest out) := by
  constructor
  · intro k hit
    cases first : run with
    | none => rw [first] at hit; cases hit
    | some j =>
      obtain ⟨cs,h,pos⟩ := m.sound j first
      rw [first] at hit
      obtain ⟨rs,g,after⟩ := (step _ _ pos).sound k hit
      exact ⟨_,⟨_,h,g⟩,after⟩
  · rintro out ⟨cs,h,g⟩
    obtain ⟨j,e,pos⟩ := m.complete _ h
    rw [e]
    exact (step _ _ pos).complete out g

theorem skip_spec (h : Suffix s pos src) : Shift s (skip s pos) (Gap src) := by
  rw [skip]
  cases src with
  | nil =>
    rw [dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    apply (Shift.at_ h).transfer
    intro tail
    exact ⟨fun g => by cases g; rfl, fun e => by cases e; exact .eof⟩
  | cons c cs =>
    rw [dif_pos h.inside]
    have spec := Grammar.Lexer.leading_spec h true 1 1
    cases read : Vive.Surface.Lexer.leading s true pos 1 1 h.inside with
    | visible b =>
      rw [read] at spec
      have yes : (select true c cs).visible := by rw [spec.2]; repeat' first | rfl | split
      exact (Shift.at_ h).transfer (fun _ => live yes)
    | unfinished =>
      rw [read] at spec
      constructor
      · intro _ e; cases e
      · intro _ g
        cases g with
        | visible yes => rw [spec.1] at yes; cases yes
        | move _ span =>
          rw [spec.1] at span
          exact (span.exists spec.2).elim
    | skip i l k =>
      rw [read] at spec
      obtain ⟨no,part,rest,span,eq⟩ := spec
      have after : Suffix s i.val rest := by
        rw [(Prod.mk.inj eq).1]
        rw [span.split] at h
        exact h.advance
      exact (skip_spec after).transfer (fun _ => move no span)
termination_by s.utf8ByteSize - pos
decreasing_by have := i.property; have := h.inside; omega

end ViveProofs.CoreSyntax.Preamble
