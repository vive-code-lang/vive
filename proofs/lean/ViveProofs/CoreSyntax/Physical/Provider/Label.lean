-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Provider
import ViveProofs.Text.Split
import ViveProofs.Grammar.Identifier

/-! An effect label consists of nonempty ASCII identifiers
    separated by dots. The pure effect stands alone. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Frontend.Provider (withSubject)
open Grammar.Lexical (Name)
open Text (Delimited)

def Label (s : String) :=
  s ≠ "pure" ∧ ∃ ns, Delimited '.' s.toList ns ∧ ∀ n ∈ ns, Name n

def Subject (text label subject : String) :=
  Delimited '@' text.toList [label,subject] ∧ Label label

theorem label_iff (s : String) :
    (s != "pure" && (s.splitOn ".").all (Vive.Identifier.valid ·)) ↔ Label s := by
  have parts (xs) : s.splitOn "." = xs ↔ Delimited '.' s.toList xs := Text.splitOn_iff s '.'
  simp only [Label,←parts,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Grammar.Lexical.name_iff]
  simp

theorem subject_iff : withSubject s = .ok (label,subject) ↔ Subject s label subject := by
  constructor
  · intro h
    unfold withSubject at h
    split at h
    · rename_i n t source
      split at h
      · rename_i valid
        cases h
        exact ⟨(Text.splitOn_iff _ '@').mp source,(label_iff _).mp valid⟩
      · contradiction
    · contradiction
  · rintro ⟨pieces,valid⟩
    have words : s.splitOn "@" = [label,subject] := (Text.splitOn_iff _ _).mpr pieces
    simp [withSubject,words,(label_iff label).mpr valid]
    rfl

theorem Subject.named (s : Subject text label subject) : text ≠ "pure" := by
  intro e
  rw [e] at s
  have := (Text.splitOn_iff "pure" '@').mpr s.1
  have same : "pure".splitOn "@" = ["pure"] := (Text.splitOn_one "pure" '@').mpr ⟨rfl,by decide⟩
  change "pure".splitOn "@" = _ at this
  rw [same] at this
  simp at this

end ViveProofs.CoreSyntax.Physical.Provider
