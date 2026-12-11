-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import ViveProofs.CoreSyntax.Header.Frame

/-!
# Physical procedure headers

The ordinary header reader accepts proc, method and asm proc heads.
It consumes an optional cold modifier followed by an optional deadlock
promise, then reads the signature. The name token is retained for
specialization and validation. The deadlock promise stays in the source
line for the frontend to inspect; the cold flag is in the procedure.
-/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

def Head (words : List String) (name : String) (raw : List String) : Prop :=
  words = "proc" :: name :: raw ∨ words = "method" :: name :: raw ∨ words = "asm" :: "proc" :: name :: raw

def modifiers (cold deadlock : Bool) : List String :=
  (if cold then ["cold"] else []) ++ (if deadlock then ["deadlock_free"] else [])

/-- All clauses of an ordinary header, after the optional visibility marker. -/
def Ordinary (words : List String) (p : Procedure) : Prop :=
  ∃ deadlock body, Head words p.name (modifiers p.cold deadlock ++ body) ∧ Frame body p.frame

private def starts (key : String) (words : List String) := words.head? == some key

private def strip (key : String) (words : List String) :=
  if starts key words then words.drop 1 else words

private theorem strip_eq (key : String) (words : List String) :
    words = (if starts key words then [key] else []) ++ strip key words := by
  cases words with
  | nil => simp [starts, strip]
  | cons w ws => by_cases h : w = key <;> simp [starts, strip, h]

private theorem strip_modifiers (raw : List String) :
    raw = modifiers (starts "cold" raw) (starts "deadlock_free" (strip "cold" raw))
      ++ strip "deadlock_free" (strip "cold" raw) := by
  unfold modifiers
  rw [List.append_assoc, ← strip_eq, ← strip_eq]

private theorem head_of_parse (normal : d.words.head? ≠ some "foreign")
    (read : Declaration.parseProcedure d = .ok p) : ∃ name raw, Head d.words name raw := by
  unfold Declaration.parseProcedure at read
  split at read
  · simp_all
  · exact ⟨_,_,.inl (by assumption)⟩
  · exact ⟨_,_,.inr (.inl (by assumption))⟩
  · exact ⟨_,_,.inr (.inr (by assumption))⟩
  · contradiction

private theorem parse_head (shape : Head d.words name raw) :
    Declaration.parseProcedure d = .ok p ↔
      p.name = name ∧ p.cold = starts "cold" raw ∧
        Frame (strip "deadlock_free" (strip "cold" raw)) p.frame := by
  rcases p with ⟨n,f,c⟩
  rcases shape with h | h | h
  all_goals
    simp only [Declaration.parseProcedure, h]
    change (do
      let frame ← (Signature.parse (strip "deadlock_free" (strip "cold" raw))).mapError _
      return Procedure.mk name frame (starts "cold" raw)) = .ok ⟨n,f,c⟩ ↔ _
    rw [← signature_iff]
    cases Signature.parse (strip "deadlock_free" (strip "cold" raw)) <;>
      simp [Except.mapError, bind, Except.bind, pure, Except.pure, eq_comm, and_comm, and_left_comm, and_assoc]

theorem ordinary_iff (normal : d.words.head? ≠ some "foreign") :
    Declaration.parseProcedure d = .ok p ↔ Ordinary d.words p := by
  constructor
  · intro read
    obtain ⟨name,raw,shape⟩ := head_of_parse normal read
    obtain ⟨nameEq,cold,frame⟩ := (parse_head shape).mp read
    refine ⟨starts "deadlock_free" (strip "cold" raw), _, ?_, frame⟩
    rw [nameEq, cold, ← strip_modifiers]
    exact shape
  · rintro ⟨safe, body, head, frame⟩
    apply (parse_head head).mpr
    have first : body.head? = some "in" ∨ body.head? = some "(" := by
      generalize h : p.frame = f at frame
      cases frame <;> simp
    rcases first with first | first <;> cases safe <;> cases c : p.cold <;> simp [modifiers, starts, strip, first, frame]

end ViveProofs.CoreSyntax.Header
