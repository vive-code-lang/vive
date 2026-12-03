-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import ViveProofs.Parser.Path

/-! A literal family cell retains its spelling. A symbol collects
    its maximal dotted path and any code member or wildcard. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Member (word : String) := word = "*" ∨ Vive.Identifier.valid word

def Qualified (stem : String) (s : Cursor) (value : String) (t : Cursor) :=
  if (token s).text = ":" then
    let word := (token (advance (advance s))).text
    (token (advance s)).text = ":" ∧ Member word ∧
      stem ++ "::" ++ word = value ∧ advance (advance (advance s)) = t
  else stem = value ∧ s = t

theorem qualified_iff : Reads (Frame.Family.qualified stem) s v t ↔ Qualified stem s v t := by
  simp only [Frame.Family.qualified,Qualified,Member,reads_bind]
  by_cases cp : (token s).text = ":" <;> simp [cp,reads_ite,and_assoc,exists_and_left]

theorem Qualified.span (q : Qualified stem s v t) : Span s t := by
  unfold Qualified at q
  split at q
  · rw [←q.2.2.2]
    exact (Span.advance.trans .advance).trans .advance
  · rw [←q.2]; exact .refl

def Quoted (word : String) := word.startsWith "\""
def NumericOrBound (word : String) := word.front.isDigit ∨ (Frame.Codes.qualified? word).isSome

def Value (s : Cursor) (v : String) (t : Cursor) :=
  let w := (token s).text
  if Quoted w then (Vive.Core.ByteLiterals.decode w).isOk ∧ w = v ∧ advance s = t
  else if Vive.Identifier.valid w then
    ∃ fields u, Fields (advance s) fields u ∧ Qualified (spelling w fields) u v t
  else NumericOrBound w ∧ w = v ∧ advance s = t

theorem value_iff : Reads Frame.Family.value s v t ↔ Value s v t := by
  simp only [Frame.Family.value,Value,Quoted,NumericOrBound,reads_bind,reads_take]
  simp only [and_assoc,exists_and_left,exists_eq_left']
  by_cases q : (token s).text.startsWith "\""
  · simp only [q,↓reduceIte]
    cases Vive.Core.ByteLiterals.decode (token s).text <;> simp [Except.isOk,Except.toBool]
  · simp only [if_neg q,pure_bind]
    by_cases id : Vive.Identifier.valid (token s).text
    · simp only [id,↓reduceIte,reads_bind,referenceFields_iff,qualified_iff]
      constructor
      · rintro ⟨_,u,⟨xs,f,rfl⟩,member⟩; exact ⟨xs,u,f,member⟩
      · rintro ⟨xs,u,f,member⟩; exact ⟨_,u,⟨xs,f,rfl⟩,member⟩
    · simp [id,reads_ite]

theorem Value.span (v : Value s word t) : Span s t ∧ s.pos < t.pos := by
  simp only [Value] at v
  split at v
  · rw [←v.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  split at v
  · obtain ⟨xs,u,fields,label⟩ := v
    have tail := fields.span.trans label.span
    exact ⟨Span.advance.trans tail,tail.2⟩
  · rw [←v.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩

end ViveProofs.Parser.Family
