-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface.Declaration
import ViveProofs.Parser.Headers.Source
import ViveProofs.Parser.Headers.Signature
import ViveProofs.Parser.Lists
import ViveProofs.Parser.Frames.Prefix
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.CoreSyntax.Header.Distinct

/-! Each interface member occupies one line. The receiver of a
    method has type Self or ref<Self>. The public method list carries
    exactly the declared associated types and sibling identities. -/
namespace ViveProofs.Parser.Frames.Interfaces
open Vive.Surface (Parse Cursor Token)
open Vive.Surface.Frame
open Vive.Source (Declaration)
open Declarations (Series manyWhile_iff)

variable {α : Type} {r : Cursor → α → Cursor → Prop}

def Row (read : Cursor → α → Cursor → Prop) (s : Cursor) (x : α) (t : Cursor) :=
  ∃ u, read s x u ∧ (token u).text = "<line>" ∧ advance u = t

private theorem row_iff {p : Parse α} (ok : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (p <* Vive.Surface.expect "<line>") s x t ↔ Row r s x t := by
  simp [seqLeft_eq_bind,ok,Row,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,h,sep,e,rfl⟩
    exact ⟨_,h,sep,e⟩
  · rintro ⟨_,h,sep,e⟩
    exact ⟨_,_,h,sep,e,rfl⟩

def Group (read : Cursor → α → Cursor → Prop) (s : Cursor) (xs : Array α) (t : Cursor) :=
  (token s).text = "<line>" ∧ Series (fun s => (token s).text ≠ "<eof>") (Row read) (advance s) xs.toList t

theorem rows_iff {p : Parse α} (ok : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (Interface.rows p) s xs t ↔ Group r s xs t := by
  simp [Interface.rows,manyWhile_iff (row_iff ok),Group,and_assoc,exists_and_left]

theorem Group.span (h : Group r s xs t) (move : ∀ {u x v}, r u x v → Span u v) : Span s t := by
  apply Span.advance.trans (h.2.span ?_)
  rintro _ _ _ ⟨_,item,_,rfl⟩
  exact (move item).trans .advance

def inHeader (t _ : Token) := !["<line>","<eof>"].contains t.text

def Method (scope : HeaderScope) (file : Option String) (shared : Array Token) (types : List String)
    (s : Cursor) (d : Declaration) (t : Cursor) :=
  (token s).text = "fn" ∧ ∃ tail : Array Token, TokenPrefix inHeader (advance s) tail.toList t ∧
    let tokens := #[token s] ++ tail.push ((token t).toSite.token "<eof>")
    ∃ h, Headers.Tokens t.path file tokens scope.signatures {scope.defaults with parameters := types} "" h shared (t.typeName?.map (Vive.Surface.TypeLookup.shadow (Vive.Surface.Frame.parameterSites t.tokens types))) ∧
      Vive.Identifier.valid h.declaration.procedure.get!.name true ∧ h.expression.isEmpty ∧ ¬ Logical.hasBodyMarker tokens ∧
      h.inputs.head?.any (fun x => ["Self","ref<Self>"].contains x.ty) ∧ h.declaration = d

theorem method_iff : Reads (Interface.memberHeader scope file shared types) s d t ↔ Method scope file shared types s d t := by
  unfold Method inHeader
  simp [Interface.memberHeader,Headers.parseTokens_iff,takePrefix_iff,lift_iff,
    reads_ite,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨_,_,src,_,h,n,no,plain,ty,rfl,rfl⟩
    exact ⟨_,src,_,h,n,no,plain,ty,rfl⟩
  · rintro ⟨_,src,_,h,n,no,plain,ty,rfl⟩
    exact ⟨_,_,src,_,h,n,no,plain,ty,rfl,rfl⟩

theorem Method.span (h : Method scope file shared types s d t) : Span s t := by
  obtain ⟨_,_,pre,_⟩ := h
  exact Span.advance.trans pre.span

theorem Method.checked (read : Method scope file shared types s d t) :
    ∃ q, d.procedure = some q ∧ Vive.Identifier.valid q.name true ∧ d.header.file = file := by
  obtain ⟨_,_,_,_,parsed,valid,_,_,_,rfl⟩ := read
  obtain ⟨_,present,location⟩ := parsed.procedure
  exact ⟨_,present,by simpa [present] using valid,location⟩

/-- A public label carries the original site and the lexical name used
    by procedure signatures, including protected words. -/
def Label (s : Cursor) (v : Token) (t : Cursor) :=
  (token s).operandName.unquoted = v ∧ Headers.Symbol s v.text t

theorem label_iff : Reads Logical.placeToken s v t ↔ Label s v t := by
  by_cases eq : (token s).operandName.unquoted = v <;>
    simp [Logical.placeToken,bindingName,Vive.Surface.booleanWord,reads_ite,Label,Headers.Symbol,
      Grammar.Lexical.name_iff,eq,and_assoc,exists_and_left]

theorem Label.span (h : Label s v t) : Span s t := h.2.span

private theorem labels_iff : Reads (Vive.Surface.Parser.commaList Logical.placeToken) s xs t ↔
    Separated Label s xs.toList t := by
  rw [commaList_iff]
  exact ⟨fun h => h.map (fun _ _ _ => label_iff.mp),fun h => h.map (fun _ _ _ => label_iff.mpr)⟩

inductive Parameters (s : Cursor) : List String → Cursor → Prop
  | absent (no : (token s).text ≠ "<") : Parameters s [] s
  | names (op : (token s).text = "<") (params : Separated Label (advance s) xs u)
      (cl : (token u).text = ">") : Parameters s (xs.map (·.text)) (advance u)

theorem parameters_iff : Reads Interface.parameters s vals t ↔ Parameters s vals t := by
  simp [Interface.parameters,accept_bind,labels_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨op,_,_,params,cl,rfl,rfl⟩)
    · exact .absent no
    · exact .names op params cl
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | @names xs u op params cl => exact .inr ⟨op,xs.toArray,u,params,cl,rfl,rfl⟩

theorem Parameters.span (h : Parameters s ns t) : Span s t := by
  cases h with
  | absent => exact .refl
  | names _ params => exact (Span.advance.trans (params.span (fun n => n.span))).trans .advance

def siblings (rows : List Declaration) := rows.map (·.procedure.get!.name)

def Common (scope : HeaderScope) (name : Token) (s : Cursor) (shared : Array Token) (t : Cursor) :=
  if (token s).text = "<line>" then shared = #[] ∧ s = t else
    ∃ args : Array Token, TokenPrefix inHeader s args.toList t ∧ ∃ ts h,
      Headers.Named scope t.path (#[name.toSite.token "signature", name] ++ args.push ((token t).toSite.token "<eof>")) ts h ∧
      Logical.InputGroup.eligible (Headers.parametersOf ts) ∧ Logical.InputGroup.contents (Headers.parametersOf ts) = shared

theorem common_iff : Reads (Interface.common scope n) s group t ↔ Common scope n s group t := by
  unfold Common inHeader
  by_cases marker : (token s).text = "<line>"
  · simp [Interface.common,marker,and_assoc,exists_and_left]
  · simp [Interface.common,marker,takePrefix_iff,lift_iff,reads_ite,Prod.exists,
      Headers.named_iff,Headers.parametersOf,and_assoc,exists_and_left]
    simp only [←and_assoc,exists_and_right,exists_eq_right]

theorem Common.span (h : Common scope name s shared t) : Span s t := by
  unfold Common at h
  split at h
  · rw [←h.2]; exact .refl
  · obtain ⟨_,read,_⟩ := h; exact read.span

def Protocol (scope : HeaderScope) (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  ∃ n u, Label s n u ∧ ∃ params w, Parameters u params w ∧
    ∃ shared v, Common scope n w shared v ∧ ∃ rows, Group (Method scope file shared ("Self" :: params)) v rows t ∧
    siblings rows.toList ≠ [] ∧ ("Self" :: params ++ siblings rows.toList).Nodup ∧
    ds.toList = rows.toList.map (Interface.method vis n.text ("Self" :: params) (siblings rows.toList) scope.defaults.inlineOpen)

theorem protocol_iff : Reads (Interface.protocol scope file vis) s ds t ↔ Protocol scope file vis s ds t := by
  simp only [Interface.protocol,reads_bind,label_iff,parameters_iff,common_iff,rows_iff method_iff]
  simp [-List.nodup_cons,Protocol,siblings,reads_ite,CoreSyntax.allDistinct_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,n,_,_,params,_,_,common,_,_,rows,has,unique,rfl,rfl⟩
    exact ⟨_,_,n,_,_,params,_,_,common,_,rows,has,unique,rfl⟩
  · rintro ⟨_,_,n,_,_,params,_,_,common,_,rows,has,unique,values⟩
    exact ⟨_,_,n,_,_,params,_,_,common,_,_,rows,has,unique,Array.toList_inj.mp values.symm,rfl⟩

theorem Protocol.span (h : Protocol scope file vis s ds t) : Span s t := by
  obtain ⟨_,_,id,_,_,params,_,_,prefix_,_,rows,_⟩ := h
  exact ((id.span.trans params.span).trans prefix_.span).trans (rows.span (fun x => x.span))

theorem Protocol.nonempty (h : Protocol scope file vis s ds t) : ds ≠ #[] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rows,_,inh,_,eq⟩ := h
  rintro rfl
  have none : rows.toList = [] := by simpa using eq.symm
  simp [siblings,none] at inh

end ViveProofs.Parser.Frames.Interfaces
