-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

abbrev Vocabulary := List String

private theorem adds (h : Indexed m xs) :
    Codes.addMember family line m k = .ok out ↔ Legal (xs ++ [k]) ∧ out = m.insert k m.size := by
  rw [h.legal.extends, ← Grammar.Lexical.name_iff, ← h.member]
  unfold Codes.addMember
  rw [Std.HashMap.mem_iff_contains]
  cases Vive.Identifier.valid k <;> cases m.contains k <;>
    simp [Vive.Source.Line.problem, bind, Except.bind, pure, Except.pure, eq_comm]

/-- A reader appends a specified sequence to every valid initial dictionary.
    An invalid or repeated name is precisely an admission failure. -/
structure Appends (names : Vocabulary) (read : CodeGroup → Except String CodeGroup) : Prop where
  sound : ∀ {initial xs out}, Indexed initial xs → read initial = .ok out → Indexed out (xs ++ names)
  complete : ∀ {initial xs}, Indexed initial xs → Legal (xs ++ names) → ∃ out, read initial = .ok out

private theorem add_member (family : String) (line : Vive.Source.Line) (name : String) :
    Appends [name] (Codes.addMember family line · name) where
  sound h ok := by
    obtain ⟨next,rfl⟩ := (adds h).mp ok
    exact h.insert next
  complete h next := ⟨_,(adds h).mpr ⟨next,rfl⟩⟩

private theorem Appends.fold {xs : List α} (spelling : α → Vocabulary)
    (step : CodeGroup → α → Except String CodeGroup)
    (valid : ∀ a, Appends (spelling a) (step · a)) :
    Appends (xs.flatMap spelling) (xs.foldlM step) := by
  induction xs with
  | nil =>
    constructor
    · intro is ys os h pass
      cases pass
      simpa using h
    · exact fun _ _ => ⟨_,rfl⟩
  | cons x tail ih =>
    constructor
    · intro is ys os h pass
      rw [List.foldlM_cons] at pass
      obtain ⟨_,left,right⟩ := bind_ok pass
      have next := (valid x).sound h left
      simpa using ih.sound next right
    · intro is ys input h
      rw [List.flatMap_cons, ← List.append_assoc] at h
      obtain ⟨mid,ok⟩ := (valid x).complete input h.prefix
      have next := (valid x).sound input ok
      obtain ⟨out,rest⟩ := ih.complete next h
      refine ⟨out,?_⟩
      rw [List.foldlM_cons,ok]
      exact rest

private theorem add_line (family : String) (line : Vive.Source.Line) :
    Appends line.words (Codes.addLine family · line) := by
  have each := Appends.fold (xs := line.words) (fun s => [s]) _ (add_member family line)
  simpa [Codes.addLine] using each

def names (body : Array Vive.Source.Line) : List String := body.toList.flatMap (·.words)

theorem body (family : String) (lines : Array Vive.Source.Line) :
    Appends (names lines) (lines.foldlM (Codes.addLine family) ·) := by
  simp only [names, ← Array.foldlM_toList]
  exact Appends.fold _ _ (add_line family)

end ViveProofs.Codes
