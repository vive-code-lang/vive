-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Headers
import ViveProofs.Parser.Declarations.Claims
import ViveProofs.Parser.Declarations.Names
import ViveProofs.Parser.Path

/-! Arguments to a private operation. Every named list preserves
source order and has distinct formals. Numeric operands represent
their exact integer value within the operation word range. -/
namespace ViveProofs.Parser.Operations

open Vive.Surface (Token Cursor Parse)
open Vive.Surface.Operations (Input)
open Vive.Surface.Operations.Reader (arguments roleBinding bindings word inputs literals incoming returnValue)
open Declarations (Name Parens Advancing)
open Grammar.Lexical (Integer)

def Args (r : Cursor → α → Cursor → Prop) (key : α → Token) (s : Cursor) (xs : Array α) (t : Cursor) :=
  Parens r s xs.toList t ∧ (xs.toList.map (fun x => (key x).text)).Nodup

theorem args_iff {p : Parse α} (item : ∀ s x t, Reads p s x t ↔ r s x t) :
    Reads (arguments p key message) s xs t ↔ Args r key s xs t := by
  simp [arguments, Declarations.parens_iff, Declarations.claimBy_iff, and_assoc,exists_and_left]
  constructor
  · rintro ⟨ys,u,els,claims,rfl,rfl⟩
    exact ⟨els.map (fun s x t => (item s x t).mp), Declarations.empty_claims.mp claims⟩
  · rintro ⟨els,nd⟩
    exact ⟨_,_,els.map (fun s x t => (item s x t).mpr),Declarations.empty_claims.mpr nd,rfl,rfl⟩

abbrev Roles := Array (Token × Token)
abbrev WordValues := Array (Token × UInt64)
abbrev Output := Option Token × Token

inductive Role (s : Cursor) : Token × Token → Cursor → Prop
  | binding (formal : Name s n u) (sep : (token u).text = ":") (actual : Name (advance u) arg v) :
      Role s (n,arg) v

inductive Word (s : Cursor) : Token × UInt64 → Cursor → Prop
  | bounded (digit : (token s).text.front.isDigit) (integer : Integer (token s).text n) (fits : n < 2^32) :
      Word s (token s,n.toUInt64) (advance s)

inductive Bound (s : Cursor) : Token × UInt64 → Cursor → Prop
  | named (formal : Name s n u) (sep : (token u).text = ":") (value : Word (advance u) (tok,z) v)
      (stop : (token v).text = "," ∨ (token v).text = ")") : Bound s (n,z) v

inductive Incoming (s : Cursor) : Input → Cursor → Prop
  | selected (name : Name s n u) (sep : (token u).text = ":") (selector : Path (advance u) selectorName v)
      (two : selectorName.text.splitOn "." = [op,formal]) (opening : (token v).text = "(")
      (anchor : Name (advance v) a w) (close : (token w).text = ")") :
      Incoming s ⟨n,op,formal,a⟩ (advance w)

inductive ResultRole (s : Cursor) : Output → Cursor → Prop
  | same (name : Name s n u) (stop : (token u).text ≠ ":") : ResultRole s (none,n) u
  | fromRole (name : Name s n u) (sep : (token u).text = ":")
      (plain : ¬(token (advance u)).text.front.isDigit ∧ (token (advance u)).text ≠ "-")
      (value : Name (advance u) a v) : ResultRole s (some n,a) v
  | fromWord (name : Name s n u) (sep : (token u).text = ":") (value : Word (advance u) (tok,z) v) :
      ResultRole s (some n,{tok with text := toString z.toNat}) v

abbrev BoundRoles := Args Role Prod.fst
abbrev BoundWords := Args Bound Prod.fst
abbrev IncomingRoles := Args Incoming Input.name

theorem role_iff : Reads roleBinding s val t ↔ Role s val t := by
  simp [roleBinding,Declarations.name_iff,-reads_identifier,and_assoc,exists_and_left]
  exact ⟨fun ⟨_,_,f,sep,_,v,eq⟩ => eq ▸ .binding f sep v,
    fun h => by cases h with | binding f sep v => exact ⟨_,_,f,sep,_,v,rfl⟩⟩

private theorem reads_number : Reads (Vive.Surface.number x) s n t ↔ Integer x.text n ∧ s = t :=
  finish_iff.symm.trans (Grammar.Lexical.number_iff ..)

theorem word_iff : Reads (word code) s w t ↔ Word s w t := by
  simp [word,reads_number,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨digit,n,int_,fits,rfl,rfl⟩
    exact .bounded digit int_ (by omega)
  · rintro ⟨digit,int_,fits⟩
    exact ⟨digit,_,int_,by omega,rfl,rfl⟩

theorem bound_iff : Reads (Vive.Surface.Operations.Reader.literal lexical) s val t ↔ Bound s val t := by
  simp [Vive.Surface.Operations.Reader.literal,word_iff,Declarations.name_iff,-reads_identifier,
    reads_ite,Prod.exists,and_assoc,exists_and_left]
  constructor
  · rintro ⟨n,u,formal,sep,tok,val,v,read,stop,rfl,rfl⟩
    exact .named formal sep read stop
  · rintro ⟨formal,sep,value,stop⟩
    exact ⟨_,_,formal,sep,_,_,_,value,stop,rfl,rfl⟩

theorem incoming_iff : Reads incoming s val t ↔ Incoming s val t := by
  simp [incoming,Declarations.name_iff,-reads_identifier,reference_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨n,u,name,sep,id,v,selector,read⟩
    split at read
    next op formal two =>
      simp [Declarations.name_iff,-reads_identifier,and_assoc,exists_and_left] at read
      obtain ⟨opening,_,_,anchor,close,rfl,rfl⟩ := read
      exact .selected name sep selector two opening anchor close
    next => simp at read
  · rintro ⟨name,sep,selector,two,opening,anchor,close⟩
    refine ⟨_,_,name,sep,_,_,selector,?_⟩
    simp [two,Declarations.name_iff,-reads_identifier,and_assoc,exists_and_left,opening]
    exact ⟨_,_,anchor,close,rfl,rfl⟩

private theorem Word.digit (h : Word s tok t) : (token s).text.front.isDigit := by cases h; assumption

theorem resultRole_iff : Reads returnValue s val t ↔ ResultRole s val t := by
  simp [returnValue,Declarations.name_iff,-reads_identifier,word_iff,reads_ite,Prod.exists,and_assoc,exists_and_left]
  constructor
  · rintro ⟨n,u,name,(⟨stop,rfl,rfl⟩ | ⟨sep,(⟨_,tok,z,value,rfl⟩ | ⟨plain,sign,_,value,rfl⟩)⟩)⟩
    · exact .same name stop
    · exact .fromWord name sep value
    · exact .fromRole name sep ⟨by simpa,sign⟩ value
  · intro h
    cases h with
    | same name stop => exact ⟨_,_,name,.inl ⟨stop,rfl,rfl⟩⟩
    | fromRole name sep skip value =>
      exact ⟨_,_,name,.inr ⟨sep,.inr ⟨by simpa using skip.1,skip.2,_,value,rfl⟩⟩⟩
    | fromWord name sep value => exact ⟨_,_,name,.inr ⟨sep,.inl ⟨.inl value.digit,_,_,value,rfl⟩⟩⟩

theorem bindings_iff : Reads bindings s args t ↔ BoundRoles s args t := args_iff (fun _ _ _ => role_iff)
theorem literals_iff : Reads (literals lexical) s args t ↔ BoundWords s args t := args_iff (fun _ _ _ => bound_iff)
theorem inputs_iff : Reads inputs s args t ↔ IncomingRoles s args t := args_iff (fun _ _ _ => incoming_iff)

theorem results_iff : Reads (Vive.Surface.Parser.parens returnValue) s args t ↔ Parens ResultRole s args.toList t := by
  rw [Declarations.parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => resultRole_iff.mp),fun h => h.map (fun _ _ _ => resultRole_iff.mpr)⟩

theorem Role.span (h : Role s arg t) : Span s t := by
  obtain ⟨formal,_,value⟩ := h
  exact (formal.span.trans .advance).trans value.span

theorem Word.exact (h : Word s v t) :
    Integer (token s).text v.2.toNat ∧ v.2.toNat < 2^32 := by
  cases h with
  | @bounded n digit int_ bound =>
    have fits : n < 2^64 := by omega
    have same : n.toUInt64.toNat = n := by simp [Nat.toUInt64, Nat.mod_eq_of_lt fits]
    exact ⟨same.symm ▸ int_,same.symm ▸ bound⟩

theorem Word.span (h : Word s tok t) : Span s t := by cases h; exact .advance

theorem Bound.span (h : Bound s arg t) : Span s t := by
  obtain ⟨formal,_,value,_⟩ := h
  exact (formal.span.trans .advance).trans value.span

theorem Incoming.span (h : Incoming s input t) : Span s t := by
  obtain ⟨name,_,selector,_,_,anchor,_⟩ := h
  exact ((((name.span.trans .advance).trans selector.span.1).trans .advance).trans anchor.span).trans .advance

theorem ResultRole.span (h : ResultRole s arg t) : Span s t := by
  cases h with
  | same name => exact name.span
  | fromRole n _ _ v | fromWord n _ v => exact (n.span.trans .advance).trans v.span

theorem BoundRoles.span (h : BoundRoles s args t) : Span s t := h.1.span (fun a => a.span)
theorem BoundWords.span (h : BoundWords s args t) : Span s t := h.1.span (fun a => a.span)
theorem IncomingRoles.span (h : IncomingRoles s args t) : Span s t := h.1.span (fun a => a.span)

end ViveProofs.Parser.Operations
