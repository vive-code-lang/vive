-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import ViveProofs.Parser.Path
import ViveProofs.Grammar.Integer

/-! A literal family cell retains its spelling. A symbol collects
    its maximal dotted path and any code member or wildcard. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Member (word : String) := word = "*" ∨ Vive.Identifier.valid word

open scoped Pass.Recursion

def Index (raw : String) := Vive.Surface.Frame.placeName raw ∨ Grammar.Lexical.integer raw

def IndexStep (stem : String) (s : Cursor) (v : ForInStep String) (t : Cursor) :=
  if (token s).text = "[" then
    let index := (token (advance s)).text
    Index index ∧ (token (advance (advance s))).text = "]" ∧
      ∃ xs, Fields (advance (advance (advance s))) xs t ∧
        .yield (spelling (stem ++ "[" ++ index ++ "]") xs) = v
  else .done stem = v ∧ s = t

abbrev Indices := Steps IndexStep

private def step (stem : String) : Parse (ForInStep String) := do
  if ← accept "[" then
    let i ← take
    unless Vive.Surface.Frame.placeName i.text do discard (number i)
    expect "]"
    return .yield (← referenceFields (stem ++ "[" ++ i.text ++ "]"))
  return .done stem

private theorem reads_number : Reads (number x) s n t ↔ Grammar.Lexical.Integer x.text n ∧ s = t :=
  finish_iff.symm.trans (Grammar.Lexical.number_iff ..)

private theorem step_eq : Reads (step stem) s v t ↔ IndexStep stem s v t := by
  simp only [step,IndexStep,reads_bind]
  by_cases bracket : (token s).text = "[" <;> simp [bracket,reads_ite,and_assoc,exists_and_left]
  by_cases named : Vive.Surface.Frame.placeName (token (advance s)).text <;>
    simp [named, Index, discard, reads_number,Grammar.Lexical.integer_iff, referenceFields_iff,
      and_assoc,exists_and_left]
  all_goals intros; constructor
  all_goals first
    | rintro ⟨_,⟨xs,fields,rfl⟩,eq⟩; exact ⟨xs,fields,eq⟩
    | rintro ⟨xs,fields,eq⟩; exact ⟨_,⟨xs,fields,rfl⟩,eq⟩

theorem indices_iff : Reads (Frame.Family.indices stem) s v t ↔ Indices stem s v t := by
  have eq : Frame.Family.indices stem = Pass.Recursion.loop step stem := by
    unfold Frame.Family.indices step
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,loop_iff]
  have same : (fun arg => Reads (step arg)) = IndexStep := by
    funext a b c d
    exact propext step_eq
  rw [same]

theorem Indices.span (h : Indices stem s v t) : Span s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .refl
  | more next _ ih =>
    simp [IndexStep] at next
    obtain ⟨_,_,_,_,fields,_⟩ := next
    exact ((Span.advance.trans .advance).trans .advance).trans (fields.span.trans ih)

def Qualified (stem : String) (s : Cursor) (value : String) (t : Cursor) :=
  if (token s).text = ":" then
    let word := (token (advance (advance s))).text
    (token (advance s)).text = ":" ∧ Member word ∧
      stem ++ "::" ++ word = value ∧ advance (advance (advance s)) = t
  else Indices stem s value t

theorem qualified_iff : Reads (Frame.Family.qualified stem) s v t ↔ Qualified stem s v t := by
  simp only [Frame.Family.qualified,Qualified,Member,reads_bind]
  by_cases cp : (token s).text = ":" <;> simp [cp,indices_iff,reads_ite,and_assoc,exists_and_left]

theorem Qualified.span (q : Qualified stem s v t) : Span s t := by
  unfold Qualified at q
  split at q
  · rw [←q.2.2.2]
    exact (Span.advance.trans .advance).trans .advance
  · exact q.span

def Quoted (word : String) := word.startsWith "\""
def NumericOrBound (word : String) := word.front.isDigit ∨ (Frame.Codes.qualified? word).isSome

def Value (s : Cursor) (v : String) (t : Cursor) :=
  let w := (token s).text
  if Quoted w then (Vive.Core.ByteLiterals.decode w).isOk ∧ w = v ∧ advance s = t
  else if Vive.Surface.Frame.placeName w then
    ∃ fields u, Fields (advance s) fields u ∧ Qualified (spelling w fields) u v t
  else NumericOrBound w ∧ w = v ∧ advance s = t

theorem value_iff : Reads Frame.Family.value s v t ↔ Value s v t := by
  simp only [Frame.Family.value,Value,Quoted,NumericOrBound,reads_bind,reads_take]
  simp only [and_assoc,exists_and_left,exists_eq_left']
  by_cases q : (token s).text.startsWith "\""
  · simp only [q,↓reduceIte]
    cases Vive.Core.ByteLiterals.decode (token s).text <;> simp [Except.isOk,Except.toBool]
  · simp only [if_neg q,pure_bind]
    by_cases id : Vive.Surface.Frame.placeName (token s).text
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
