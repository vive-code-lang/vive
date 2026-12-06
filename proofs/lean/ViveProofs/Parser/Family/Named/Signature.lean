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

def LocalName (s : Cursor) (key : String) (t : Cursor) :=
  (token s).text = "{" ∧ Named (advance s) (name s).text ∧ (name s).text = key ∧
  (token (advance (advance s))).text = "}" ∧ start s = t

theorem LocalName.span (h : LocalName s key t) : Span s t ∧ s.pos < t.pos := by
  rw [←h.2.2.2.2]
  exact ⟨start_span,by simp only [start,advance]; omega⟩

theorem local_iff : Reads Frame.DeclarationFamily.localName s key t ↔ LocalName s key t := by
  simp [Frame.DeclarationFamily.localName,LocalName,name,start,and_assoc,exists_and_left]
  simp [and_comm,and_left_comm,and_assoc]

abbrev LocalNames := Series LocalName (Probe true ",")

def Suffix (stmts : Bool) (args : Array String) (s : Cursor) (locals : Option (Array String)) (t : Cursor) :=
  if stmts && (token s).text == "local" then
    ∃ keys, locals = some keys ∧ LocalNames (advance s) keys.toList t ∧
     (args.toList.map Frame.Family.unbraced ++ keys.toList).Nodup
  else locals = none ∧ s = t

def Definition (stmts : Bool) (s : Cursor) (out : Token × Array String × Option (Array String)) (t : Cursor) :=
  ∃ u, Signature stmts s (out.1,out.2.1) u ∧ Suffix stmts out.2.1 u out.2.2 t

theorem definition_iff : Reads (Frame.DeclarationFamily.definition stmts) s out t ↔ Definition stmts s out t := by
  have comma : ∀ {s w t}, Reads (accept ",") s w t ↔ Probe true "," s w t := probe_iff (enabled:=true)
  rcases out with ⟨nm,args,locals⟩
  unfold Frame.DeclarationFamily.definition Definition
  rw [reads_bind]
  simp only [signature_iff,Prod.exists]
  cases stmts <;> simp [Suffix,LocalNames,series_as local_iff comma,reads_ite,CoreSyntax.allDistinct_iff,and_assoc,exists_and_left]

  · constructor
    · rintro ⟨_,_,_,h,rfl,rfl,rfl,rfl⟩; exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨_,_,_,h,rfl,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,u,h,(⟨no,rfl,rfl,rfl,rfl⟩|⟨yes,k,_,keys,distinct,rfl,rfl,rfl,rfl⟩)⟩
      · exact ⟨_,h,by simp [no]⟩
      · exact ⟨_,h,by simp [yes,keys,distinct]⟩
    · rintro ⟨u,h,suffix⟩
      refine ⟨_,_,_,h,?_⟩
      split at suffix
      · obtain ⟨k,rfl,keys,distinct⟩ := suffix
        exact .inr ⟨by assumption,k,t,keys,distinct,rfl,rfl,rfl,rfl⟩
      · exact .inl ⟨by assumption,rfl,rfl,suffix.1.symm,suffix.2⟩

theorem LocalNames.closes (h : LocalNames s keys t) : Span s t ∧ Closing "}" t := by
  induction h with
  | last item sep =>
    unfold Probe at sep
    split at sep
    · cases sep.1
    · obtain ⟨_,_,_,mark,rfl⟩ := item
      rw [←sep.2]; exact ⟨start_span,_,mark,rfl⟩
  | next item sep _ ih =>
    rw [←item.2.2.2.2] at sep
    exact ⟨(start_span.trans sep.span).trans ih.1,ih.2⟩

theorem Definition.closes (h : Definition stmts s out t) :
    Span s t ∧ Closing (if out.2.2.isSome then "}" else ")") t := by
  obtain ⟨u,first,rest⟩ := h
  unfold Suffix at rest
  split at rest
  · obtain ⟨_,some_,names,_⟩ := rest
    rw [some_]
    exact ⟨(first.closes.1.trans .advance).trans names.closes.1,names.closes.2⟩
  · rw [rest.1, ←rest.2]; exact first.closes

end Declared

end ViveProofs.Parser.Family
