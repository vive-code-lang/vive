-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Interface.Declaration
import ViveProofs.Parser.Headers.Source
import ViveProofs.Parser.Frames.Prefix
import ViveProofs.Parser.Frames.Procedure
import ViveProofs.Parser.Declarations.Names
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.CoreSyntax.Header.Distinct

/-! Interface members admit a final delimiter. The receiver of a
    method has type Self or ref<Self>. The public method list carries
    exactly the declared associated types and sibling identities. -/
namespace ViveProofs.Parser.Frames.Interfaces
open Vive.Surface (Parse Cursor Token)
open Vive.Surface.Frame hiding name Declaration
open Vive.Source (Declaration)
open Declarations (Series manyWhile_iff)

def Separator (commas : Bool) (s t : Cursor) :=
  ((token s).text = "}" ∧ s = t) ∨
  (((token s).text = ";" ∨ (commas ∧ (token s).text = ",")) ∧ advance s = t)

theorem delimiter_iff : Reads (Interface.delimiter commas) s () t ↔ Separator commas s t := by
  cases commas <;> simp [Interface.delimiter,Separator,reads_ite,accept_bind,and_assoc,exists_and_left]
  all_goals by_cases a : (token s).text = "}" <;> by_cases b : (token s).text = "," <;> simp_all

theorem Separator.span (h : Separator commas s t) : Span s t := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact .refl
  · exact .advance

variable {α : Type} {r : Cursor → α → Cursor → Prop}

def Row (commas : Bool) (read : Cursor → α → Cursor → Prop) (s : Cursor) (x : α) (t : Cursor) :=
  ∃ u, read s x u ∧ Separator commas u t

private theorem row_iff {p : Parse α} (ok : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (p <* Interface.delimiter commas) s x t ↔ Row commas r s x t := by
  change Reads (p >>= fun a => Interface.delimiter commas >>= fun _ => pure a) s x t ↔ _
  simp [ok,Row,and_assoc]
  constructor
  · rintro ⟨_,_,value,⟨⟨⟩,stop⟩,rfl⟩
    exact ⟨_,value,delimiter_iff.mp stop⟩
  · rintro ⟨_,value,stop⟩
    exact ⟨_,_,value,⟨(),delimiter_iff.mpr stop⟩,rfl⟩

def Group (commas : Bool) (read : Cursor → α → Cursor → Prop) (s : Cursor) (xs : Array α) (t : Cursor) :=
  (token s).text = "{" ∧ ∃ u, Series (fun s => (token s).text ≠ "}") (Row commas read) (advance s) xs.toList u ∧
    (token u).text = "}" ∧ advance u = t

theorem braced_iff {p : Parse α} (ok : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (Interface.braced p commas) s xs t ↔ Group commas r s xs t := by
  simp [Interface.braced,manyWhile_iff (row_iff ok),Group,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨_,_,rows,stop,e,rfl⟩
    exact ⟨_,rows,stop,e⟩
  · rintro ⟨_,rows,stop,e⟩
    exact ⟨_,_,rows,stop,e,rfl⟩

theorem Group.span (h : Group commas r s xs t) (move : ∀ {u x v}, r u x v → Span u v) : Span s t := by
  obtain ⟨_,_,rows,_,rfl⟩ := h
  apply (Span.advance.trans (rows.span ?_)).trans .advance
  rintro _ _ _ ⟨_,item,sep⟩
  exact (move item).trans sep.span

def inHeader (t _ : Token) := ![";","}","<eof>"].contains t.text

def Method (scope : HeaderScope) (file : Option String) (shared : Array Token) (s : Cursor) (d : Declaration) (t : Cursor) :=
  ∃ tail : Array Token, TokenPrefix inHeader (if (token s).text = "fn" then advance s else s) tail.toList t ∧
    let tokens := #[(token s).toSite.token "fn"] ++ tail.push ((token t).toSite.token "<eof>")
    ∃ h, Headers.Tokens t.path file tokens scope.signatures scope.defaults "" h shared ∧
      Vive.Identifier.valid h.declaration.procedure.get!.name ∧ h.expression.isEmpty ∧ ¬ Logical.hasBodyMarker tokens ∧
      h.inputs.head?.any (fun x => ["Self","ref<Self>"].contains x.ty) ∧ h.declaration = d

theorem method_iff : Reads (Interface.memberHeader scope file shared) s d t ↔ Method scope file shared s d t := by
  unfold Method inHeader
  by_cases marker : (token s).text = "fn"
  all_goals simp [Interface.memberHeader,Headers.parseTokens_iff,takePrefix_iff,lift_iff,reads_ite,reads_discard,accept_bind,marker,and_assoc,exists_and_left]
  all_goals
    constructor
    · rintro ⟨_,_,src,_,h,n,no,plain,ty,rfl,rfl⟩
      exact ⟨_,src,_,h,n,no,plain,ty,rfl⟩
    · rintro ⟨_,src,_,h,n,no,plain,ty,rfl⟩
      exact ⟨_,_,src,_,h,n,no,plain,ty,rfl,rfl⟩

theorem Method.span (h : Method scope file shared s d t) : Span s t := by
  obtain ⟨_,pre,_⟩ := h
  split at pre
  · exact Span.advance.trans pre.span
  · exact pre.span

theorem Method.checked (read : Method scope file shared s d t) :
    ∃ q, d.procedure = some q ∧ Vive.Identifier.valid q.name ∧ d.header.file = file := by
  obtain ⟨_,_,_,parsed,valid,_,_,_,rfl⟩ := read
  obtain ⟨_,present,location⟩ := parsed.procedure
  exact ⟨_,present,by simpa [present] using valid,location⟩

inductive Member (scope : HeaderScope) (file : Option String) (shared : Array Token) (s : Cursor) : Interface.Member → Cursor → Prop
  | associated (kw : (token s).text = "type") (id : LocatedName (advance s) n t) :
      Member scope file shared s (.inl n.text) t
  | method (kw : (token s).text ≠ "type") (head : Method scope file shared s d t) : Member scope file shared s (.inr d) t

theorem member_iff : Reads (Interface.member scope file shared) s x t ↔ Member scope file shared s x t := by
  rw [Interface.member,accept_bind]
  simp only [Bool.false_eq_true,↓reduceIte,pure_bind,reads_bind,locatedName_iff,method_iff,reads_pure,and_assoc]
  constructor
  · rintro (⟨kw,_,_,id,rfl,rfl⟩ | ⟨kw,_,_,m,rfl,rfl⟩)
    · exact .associated kw id
    · exact .method kw m
  · intro h
    cases h with
    | associated kw id => exact .inl ⟨kw,_,_,id,rfl,rfl⟩
    | method kw m => exact .inr ⟨kw,_,_,m,rfl,rfl⟩

theorem Member.span (h : Member scope file shared s x t) : Span s t := by
  cases h with
  | associated _ id => exact Span.advance.trans id.span
  | method _ m => exact m.span

def siblings (rows : List Interface.Member) := (Interface.methods rows).map (·.procedure.get!.name)

def inCommon (t _ : Token) := !["{",";","}","<eof>"].contains t.text

def Common (scope : HeaderScope) (name : Token) (s : Cursor) (shared : Array Token) (t : Cursor) :=
  if (token s).text = "{" then shared = #[] ∧ s = t else
    ∃ args : Array Token, TokenPrefix inCommon s args.toList t ∧ ∃ n sig,
      Logical.signatureTokens t.path (#[name.toSite.token "signature", name] ++ args.push ((token t).toSite.token "<eof>"))
        scope.defaults scope.signatures = .ok (n,sig) ∧
      Logical.InputGroup.eligible sig ∧ (Logical.InputGroup.contents sig).toArray = shared

theorem common_iff : Reads (Interface.common scope n) s group t ↔ Common scope n s group t := by
  unfold Common inCommon
  by_cases marker : (token s).text = "{"
  · simp [Interface.common,marker,and_assoc,exists_and_left]
  · simp [Interface.common,marker,takePrefix_iff,lift_iff,reads_ite,Prod.exists,and_assoc,exists_and_left]
    constructor
    · rintro ⟨args,u,raw,key,sig,parsed,active,eq,rfl⟩
      exact ⟨args,raw,key,sig,parsed,active,eq⟩
    · rintro ⟨args,raw,key,sig,parsed,active,eq⟩
      exact ⟨args,t,raw,key,sig,parsed,active,eq,rfl⟩

theorem Common.span (h : Common scope name s shared t) : Span s t := by
  unfold Common at h
  split at h
  · rw [←h.2]; exact .refl
  · obtain ⟨_,read,_⟩ := h; exact read.span

def Protocol (scope : HeaderScope) (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  ∃ n u, LocatedName s n u ∧ ∃ shared v, Common scope n u shared v ∧ ∃ rows, Group false (Member scope file shared) v rows t ∧
    siblings rows.toList ≠ [] ∧ (Interface.associated rows.toList ++ siblings rows.toList).Nodup ∧
    ds.toList = (Interface.methods rows.toList).map (Interface.method vis n.text (Interface.associated rows.toList) (siblings rows.toList) scope.defaults.inlineOpen)

theorem protocol_iff : Reads (Interface.protocol scope file vis) s ds t ↔ Protocol scope file vis s ds t := by
  simp only [Interface.protocol,reads_bind,locatedName_iff,common_iff,braced_iff member_iff]
  simp [Protocol,siblings,reads_ite,CoreSyntax.allDistinct_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,n,_,_,common,_,_,rows,has,unique,rfl,rfl⟩
    exact ⟨_,_,n,_,_,common,_,rows,has,unique,rfl⟩
  · rintro ⟨_,_,n,_,_,common,_,rows,has,unique,values⟩
    exact ⟨_,_,n,_,_,common,_,_,rows,has,unique,Array.toList_inj.mp values.symm,rfl⟩

theorem Protocol.span (h : Protocol scope file vis s ds t) : Span s t := by
  obtain ⟨_,_,id,_,_,prefix_,_,rows,_⟩ := h
  exact (id.span.trans prefix_.span).trans (rows.span (fun x => x.span))

theorem Protocol.nonempty (h : Protocol scope file vis s ds t) : ds ≠ #[] := by
  obtain ⟨_,_,_,_,_,_,rows,_,inh,_,eq⟩ := h
  rintro rfl
  have none : Interface.methods rows.toList = [] := by simpa using eq.symm
  simp [siblings,none] at inh

end ViveProofs.Parser.Frames.Interfaces
