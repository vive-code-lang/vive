-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Whole

/-! Named templates have two contexts. A family defines declarations
    and a fragment defines statements. The parameter names within
    each template form an ordered distinct sequence. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (header)

namespace Declared

def tag (statements : Bool) := if statements then "fragment" else "family"

def name (s : Cursor) := token (advance s)

def Prefix (word : String) (s : Cursor) :=
  (token s).text = word ∧ Named (advance s) (name s).text ∧ (token (advance (advance s))).text = "("

def start (s : Cursor) := advance (advance (advance s))

theorem start_span : Span s (start s) := (Span.advance.trans .advance).trans .advance

def Formals (s : Cursor) (names : Array String) (t : Cursor) :=
  if (token s).text = ")" then names = #[] ∧ advance s = t else Parameters true s names.toList t

def Signature (statements : Bool) (s : Cursor) (pair : Token × Array String) (t : Cursor) :=
  Prefix (tag statements) s ∧ name s = pair.1 ∧ Formals (start s) pair.2 t

theorem signature_iff : Reads (header statements) s pair t ↔ Signature statements s pair t := by
  cases pair
  unfold Signature Prefix tag name start header
  rw [reads_bind]
  simp only [reads_expect,reads_bind,reads_identifier,reads_pure,Prod.mk.injEq,
    and_assoc,exists_and_left,exists_eq_left']
  by_cases close : (token (advance (advance (advance s)))).text = ")" <;>
    simp [close,Formals,parameters_iff,eq_comm,and_assoc,and_comm,and_left_comm,exists_and_left]

theorem Formals.distinct (h : Formals s ns t) : ns.toList.Nodup := by
  unfold Formals at h
  split at h
  · simp [h.1]
  · exact h.distinct

theorem Formals.closes (h : Formals s ns t) : Span s t ∧ Closing ")" t := by
  unfold Formals at h
  split at h
  next tag =>
    rw [←h.2]; exact ⟨.advance,s,tag,rfl⟩
  next =>
    have span := h.span.1
    obtain ⟨_,u,_,close⟩ := h
    exact ⟨span,u,close⟩

theorem Signature.closes (h : Signature statements s pair t) : Span s t ∧ Closing ")" t :=
  ⟨start_span.trans h.2.2.closes.1,h.2.2.closes.2⟩

theorem Signature.distinct (h : Signature statements s pair t) : pair.2.toList.Nodup := h.2.2.distinct

end Declared

end ViveProofs.Parser.Family
