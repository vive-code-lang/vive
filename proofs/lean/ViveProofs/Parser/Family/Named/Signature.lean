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
  (token s).text = word ∧ Named (advance s) (name s).text

def afterName (s : Cursor) := advance (advance s)

theorem afterName_span : Span s (afterName s) := Span.advance.trans .advance

def more (s : Cursor) := (token s).text != "local" && (token s).text != "<eof>"

def More (s : Cursor) (flag : Bool) (t : Cursor) := flag = more s ∧ s = t

theorem more_iff : Reads Frame.DeclarationFamily.moreParameters s flag t ↔ More s flag t := by
  simp [Frame.DeclarationFamily.moreParameters,More,more,eq_comm]
  constructor
  · rintro ⟨_,⟨rfl,e⟩,eq⟩; exact ⟨eq,e⟩
  · rintro ⟨eq,e⟩; exact ⟨_,⟨rfl,e⟩,eq⟩

def PlainFormals (s : Cursor) (names : Array String) (t : Cursor) :=
  if more s then
    Series (Binder false) More s names.toList t ∧ (names.toList.map Frame.Family.unbraced).Nodup
  else names = #[] ∧ s = t

private theorem plainDistinct (names : Array String) :
    Reads (do
      unless Vive.allDistinct (names.toList.map Frame.Family.unbraced) do syntaxError (← peek) "duplicate family parameter"
      return names) s xs t ↔ (names.toList.map Frame.Family.unbraced).Nodup ∧ names = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct (names.toList.map Frame.Family.unbraced) <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem plain_iff : Reads Frame.DeclarationFamily.plainParameters s ns t ↔ PlainFormals s ns t := by
  unfold Frame.DeclarationFamily.plainParameters
  rw [reads_bind]
  simp only [more_iff,More,and_assoc,exists_and_left,exists_eq_left,exists_eq_left']
  cases h : more s <;> simp only [PlainFormals,h,Bool.false_eq_true,↓reduceIte,reads_pure]
  · exact and_congr eq_comm Iff.rfl
  · rw [reads_bind]
    simp only [reads_pure,and_assoc,exists_eq_left,exists_eq_left',true_and,exists_const]
    rw [reads_bind]
    simp only [series_as binder_iff more_iff,plainDistinct]
    constructor
    · rintro ⟨_,_,items,ok,rfl,rfl⟩
      exact ⟨items,ok⟩
    · rintro ⟨items,ok⟩
      exact ⟨ns,t,items,ok,rfl,rfl⟩

def Formals (s : Cursor) (names : Array String) (t : Cursor) :=
  if (token s).text = ")" then names = #[] ∧ advance s = t else Parameters true s names.toList t

def FormalList (s : Cursor) (names : Array String) (t : Cursor) :=
  if (token s).text = "(" then Formals (advance s) names t else PlainFormals s names t

theorem formals_iff : Reads Frame.DeclarationFamily.formals s ns t ↔ FormalList s ns t := by
  by_cases left : (token s).text = "(" <;> by_cases right : (token (advance s)).text = ")" <;>
    simp [Frame.DeclarationFamily.formals,FormalList,Formals,left,right,parameters_iff,plain_iff] <;> exact and_comm

def Signature (statements : Bool) (s : Cursor) (pair : Token × Array String) (t : Cursor) :=
  Prefix (tag statements) s ∧ name s = pair.1 ∧ FormalList (afterName s) pair.2 t

theorem signature_iff : Reads (header statements) s pair t ↔ Signature statements s pair t := by
  cases pair
  simp only [Signature,Prefix,tag,name,afterName,header,reads_bind,reads_expect,reads_identifier,reads_pure,
    Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left',formals_iff]
  simp [and_comm,and_left_comm]
  intro _
  constructor
  · rintro ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩; exact ⟨nm,id,xs⟩
  · rintro ⟨nm,id,xs⟩; exact ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩

theorem Formals.distinct (h : Formals s ns t) : ns.toList.Nodup := by
  unfold Formals at h
  split at h
  · simp [h.1]
  · exact h.distinct

theorem FormalList.distinct (h : FormalList s ns t) : ns.toList.Nodup := by
  unfold FormalList at h
  split at h
  · exact h.distinct
  unfold PlainFormals at h
  split at h
  · have unique := h.2
    unfold List.Nodup at unique ⊢
    rw [List.pairwise_map] at unique
    exact unique.imp (by intro a b ne eq; exact ne (congrArg _ eq))
  · simp [h.1]

theorem FormalList.span (h : FormalList s ns t) : Span s t := by
  unfold FormalList at h
  split at h
  · unfold Formals at h
    split at h
    · rw [←h.2]; exact Span.advance.trans .advance
    · exact Span.advance.trans h.span.1
  unfold PlainFormals at h
  split at h
  · exact (h.1.span Binder.span (fun h => by rw [←h.2]; exact .refl)).1
  · rw [←h.2]; exact .refl

theorem Signature.span (h : Signature statements s pair t) : Span s t :=
  afterName_span.trans h.2.2.span

theorem Signature.distinct (h : Signature statements s pair t) : pair.2.toList.Nodup := h.2.2.distinct

def start (s : Cursor) := advance (advance (advance s))

theorem start_span : Span s (start s) := (Span.advance.trans .advance).trans .advance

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

end Declared

end ViveProofs.Parser.Family
