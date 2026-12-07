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

def Input (marked : Bool) (s : Cursor) (v : Frame.TemplateInput) (t : Cursor) :=
  if marked then ∃ h : validName (token s).text,
    v = .capture (if (token s).text == "expr" then none else some ⟨(token s).text,h⟩) ∧ advance s = t
  else v = .text ∧ s = t

private theorem input_iff : Reads (Frame.DeclarationFamily.input marked) s v t ↔ Input marked s v t := by
  cases marked
  · simp [Frame.DeclarationFamily.input,Input,eq_comm]
  by_cases h : validName (token s).text <;>
    simp [Frame.DeclarationFamily.input,Frame.TemplateInput.annotated?,Input,h,and_assoc,exists_and_left,eq_comm (a:=v)]

def Formal (kind : Bool) (s : Cursor) (f : Frame.TemplateFormal) (t : Cursor) :=
  ∃ u v b, Binder false s f.key u ∧ Probe kind ":" u b v ∧ Input b v f.input t

private theorem annotation_iff : Reads (Frame.DeclarationFamily.annotation kind) s b t ↔ Probe kind ":" s b t :=
  probe_iff

theorem formal_iff : Reads (Frame.DeclarationFamily.formal kind) s f t ↔ Formal kind s f t := by
  cases f
  unfold Frame.DeclarationFamily.formal Formal
  rw [reads_bind]
  simp only [binder_iff,reads_bind,annotation_iff,input_iff,reads_pure,Frame.TemplateFormal.mk.injEq]
  constructor
  · rintro ⟨_,u,h,b,v,p,_,w,q,⟨rfl,rfl⟩,rfl⟩; exact ⟨u,v,b,h,p,q⟩
  · rintro ⟨u,v,b,h,p,q⟩; exact ⟨_,u,h,b,v,p,_,t,q,⟨rfl,rfl⟩,rfl⟩

theorem Formal.span (h : Formal k s f t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,v,b,key,mark,tag⟩ := h
  have stop : Span v t := by
    cases b
    · rw [←tag.2]; exact .refl
    · obtain ⟨_,_,rfl⟩ := tag; exact .advance
  have rest := mark.span.trans stop
  exact ⟨key.span.1.trans rest, Nat.lt_of_lt_of_le key.span.2 rest.forward⟩

def Continue (paren : Bool) := if paren then Probe true "," else More

theorem continue_iff : Reads (Frame.DeclarationFamily.moreFormals paren) s flag t ↔ Continue paren s flag t := by
  cases paren
  · exact more_iff
  · exact probe_iff (enabled:=true)

theorem Continue.span (h : Continue paren s b t) : Span s t := by
  cases paren
  · rw [←h.2]; exact .refl
  · exact Probe.span h

def Members (kind paren : Bool) (s : Cursor) (ns : Array Frame.TemplateFormal) (t : Cursor) :=
  (ns.toList.map (fun x => Frame.Family.unbraced x.key)).Nodup ∧ ∃ u,
    Series (Formal kind) (Continue paren) s ns.toList u ∧ Required paren ")" u t

private theorem unique (ns : Array Frame.TemplateFormal) :
    Reads (do
      unless Vive.allDistinct (ns.toList.map (fun x => Frame.Family.unbraced x.key)) do syntaxError (← peek) "duplicate family parameter"
      return ns) s xs t ↔ (ns.toList.map (fun x => Frame.Family.unbraced x.key)).Nodup ∧ ns = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct (ns.toList.map (fun x => Frame.Family.unbraced x.key)) <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem members_iff : Reads (Frame.DeclarationFamily.listFormals k p) s ns t ↔ Members k p s ns t := by
  unfold Frame.DeclarationFamily.listFormals Members
  rw [reads_bind]
  simp only [series_as formal_iff continue_iff,require_then,unique]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,rfl,rfl⟩; exact ⟨nd,u,items,close⟩
  · rintro ⟨nd,u,items,close⟩; exact ⟨ns,u,items,t,close,nd,rfl,rfl⟩

def FormalList (k : Bool) (s : Cursor) (ns : Array Frame.TemplateFormal) (t : Cursor) :=
  if (token s).text = "(" then
    if (token (advance s)).text = ")" then ns = #[] ∧ advance (advance s) = t
    else Members k true (advance s) ns t
  else if more s then Members k false s ns t else ns = #[] ∧ s = t

theorem formals_iff : Reads (Frame.DeclarationFamily.formals k) s ns t ↔ FormalList k s ns t := by
  by_cases left : (token s).text = "("
  · by_cases right : (token (advance s)).text = ")" <;>
      simp [Frame.DeclarationFamily.formals,FormalList,left,right,members_iff] <;> exact and_comm
  · simp [Frame.DeclarationFamily.formals,FormalList,left,more_iff,More,members_iff,and_assoc,exists_and_left]
    cases more s <;> simp [members_iff]

def Signature (statements : Bool) (s : Cursor) (pair : Token × Array Frame.TemplateFormal) (t : Cursor) :=
  Prefix (tag statements) s ∧ name s = pair.1 ∧ FormalList statements (afterName s) pair.2 t

theorem signature_iff : Reads (header statements) s pair t ↔ Signature statements s pair t := by
  cases pair
  simp only [Signature,Prefix,tag,name,afterName,header,reads_bind,reads_expect,reads_identifier,reads_pure,
    Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left',formals_iff]
  simp [and_comm,and_left_comm]
  intro _
  constructor
  · rintro ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩; exact ⟨nm,id,xs⟩
  · rintro ⟨nm,id,xs⟩; exact ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩

theorem Members.distinct (h : Members k p s ns t) : (ns.map (·.key)).toList.Nodup := by
  have nd := h.1
  simp only [Array.toList_map,List.Nodup,List.pairwise_map] at nd ⊢
  exact nd.imp (by intro a b ne eq; exact ne (congrArg _ eq))

theorem FormalList.distinct (h : FormalList k s ns t) : (ns.map (·.key)).toList.Nodup := by
  unfold FormalList at h
  split at h <;> split at h <;> first | exact Members.distinct h | simp [h.1]

theorem Members.span (h : Members k p s ns t) : Span s t := by
  obtain ⟨_,u,names,last⟩ := h
  exact (names.span Formal.span Continue.span).1.trans last.span

theorem FormalList.span (h : FormalList k s ns t) : Span s t := by
  unfold FormalList at h
  split at h <;> split at h
  · rw [←h.2]; exact Span.advance.trans .advance
  · exact Span.advance.trans h.span
  · exact h.span
  · rw [←h.2]; exact .refl

theorem Signature.span (h : Signature statements s pair t) : Span s t :=
  afterName_span.trans h.2.2.span

theorem Signature.distinct (h : Signature statements s pair t) : (pair.2.map (·.key)).toList.Nodup := h.2.2.distinct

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

def Suffix (stmts : Bool) (args : Array Frame.TemplateFormal) (s : Cursor) (locals : Option (Array String)) (t : Cursor) :=
  if stmts && (token s).text == "local" then
    ∃ keys, locals = some keys ∧ LocalNames (advance s) keys.toList t ∧
     (args.toList.map (fun x => Frame.Family.unbraced x.key) ++ keys.toList).Nodup
  else locals = none ∧ s = t

def Description (stmts : Bool) (s : Cursor) (out : Token × Array Frame.TemplateFormal × Option (Array String)) (t : Cursor) :=
  ∃ u, Signature stmts s (out.1,out.2.1) u ∧ Suffix stmts out.2.1 u out.2.2 t

private theorem description_iff : Reads (Frame.DeclarationFamily.definition stmts) s out t ↔ Description stmts s out t := by
  have comma : ∀ {s w t}, Reads (accept ",") s w t ↔ Probe true "," s w t := probe_iff (enabled:=true)
  rcases out with ⟨nm,args,locals⟩
  unfold Frame.DeclarationFamily.definition Description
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

def Definition (stmts assembly : Bool) (s : Cursor) (out : Token × Array Frame.TemplateFormal × Option (Array String)) (t : Cursor) :=
  ∃ u, Required assembly "asm" s u ∧ Description stmts u out t

abbrev reader (stmts assembly : Bool) :=
  let decl := Frame.DeclarationFamily.definition stmts
  if assembly then expect "asm" *> decl else decl

theorem definition_iff : Reads (reader stmts assembly) s out t ↔ Definition stmts assembly s out t := by
  cases assembly
  · simp [Definition,Required,reader,description_iff]
  · change Reads (expect "asm" >>= fun _ => Frame.DeclarationFamily.definition stmts) s out t ↔ _
    simp [Definition,Required,description_iff,and_assoc,exists_and_left]

end Declared

end ViveProofs.Parser.Family
