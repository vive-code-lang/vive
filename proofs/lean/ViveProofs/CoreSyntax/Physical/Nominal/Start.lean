-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs

/-! A nominal header has exactly one of the five declaration kinds.
    The prefix determines its visibility, mobility and case exposure. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Frontend.Inputs (nominalHead)
open Vive.Source (recordModifiers)

inductive Kind where
  | record | resource | variant | host | owned

def Kind.word : Kind → String
  | .record => "record"
  | .resource => "resource"
  | .variant => "variant"
  | .host => "host"
  | .owned => "opaque"

inductive Modifiers where
  | plain | hidden | mobile | hiddenMobile | sealed | sealedMobile

namespace Modifiers

def words : Modifiers → List String
  | .plain => []
  | .hidden => ["private"]
  | .mobile => ["mobile"]
  | .hiddenMobile => ["private","mobile"]
  | .sealed => ["sealed"]
  | .sealedMobile => ["sealed","mobile"]

def allowed : Modifiers → Kind → Prop
  | .plain, _ => True
  | .hidden, k => k ≠ .host ∧ k ≠ .owned
  | .mobile, k => k = .record ∨ k = .resource ∨ k = .variant
  | .hiddenMobile, k => k = .record ∨ k = .variant
  | .sealed, k | .sealedMobile, k => k = .variant

def isPrivate : Modifiers → Bool
  | .hidden | .hiddenMobile | .sealed | .sealedMobile => true
  | _ => false

def movable : Modifiers → Bool
  | .mobile | .hiddenMobile | .sealedMobile => true
  | _ => false

def expose : Modifiers → Bool
  | .sealed | .sealedMobile => true
  | _ => false

def text (m : Modifiers) (k : Kind) (more : List String) := m.words ++ k.word :: more

theorem present (h : m.allowed k) : nominalHead (text m k more) := by
  cases m <;> cases k <;> simp_all [allowed] <;> rfl

theorem read (h : m.allowed k) :
    recordModifiers (text m k more) = (m.isPrivate,m.movable,k.word :: more) := by
  cases m <;> cases k <;> simp_all [allowed] <;> rfl

theorem exposed (m : Modifiers) (k : Kind) :
    ((m.text k more).head? == some "sealed") = m.expose := by cases m <;> cases k <;> rfl

end Modifiers

def Start (ws : List String) := ∃ (m : Modifiers) (k : Kind) (tail : List String), m.allowed k ∧ ws = m.text k tail

theorem start_iff : nominalHead words ↔ Start words := by
  constructor
  · intro h
    unfold nominalHead at h
    split at h <;> simp [or_assoc] at h
    · rcases h with rfl
      exact ⟨.sealedMobile,.variant,_,by simp [Modifiers.allowed],rfl⟩
    · rcases h with rfl
      exact ⟨.sealed,.variant,_,by simp [Modifiers.allowed],rfl⟩
    · rcases h with rfl | rfl
      · exact ⟨.hiddenMobile,.record,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.hiddenMobile,.variant,_,by simp [Modifiers.allowed],rfl⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨.hidden,.record,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.hidden,.resource,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.hidden,.variant,_,by simp [Modifiers.allowed],rfl⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨.mobile,.record,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.mobile,.resource,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.mobile,.variant,_,by simp [Modifiers.allowed],rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.plain,.record,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.plain,.resource,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.plain,.variant,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.plain,.host,_,by simp [Modifiers.allowed],rfl⟩
      · exact ⟨.plain,.owned,_,by simp [Modifiers.allowed],rfl⟩
  · rintro ⟨_,_,_,ok,rfl⟩
    exact Modifiers.present ok

theorem Start.nonproc (h : Start d.header.words) : (Vive.Source.Declaration.words d).head? ≠ some "proc" := by
  obtain ⟨m,k,more,_,e⟩ := h
  unfold Vive.Source.Declaration.words
  rw [e]
  cases m <;> cases k <;> simp [Modifiers.text,Modifiers.words,Kind.word]

end ViveProofs.CoreSyntax.Physical.Nominal
