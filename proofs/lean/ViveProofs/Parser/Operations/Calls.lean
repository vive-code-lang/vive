-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Syntax
import ViveProofs.Parser.Operations.Arguments

/-! Terminal actions, including named returns, lexical forwarding,
and the two ordinary continuations of a nested call. -/
namespace ViveProofs.Parser.Operations

open Vive.Surface (Cursor Token)
open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (returning exchange call)
open Declarations (Name Parens Advancing)
abbrev BodyRule := Cursor → Array Action → Cursor → Prop

def IsEdge (s : Cursor) := (token s).text = "ok" ∨ (token s).text = "err"

inductive Return (lexical : Bool) (site : Token) (s : Cursor) : Action → Cursor → Prop
  | roles (raw : lexical = false) (values : Parens ResultRole s vs.toList t) : Return lexical site s (.finish site none vs) t
  | exit (lex : lexical = true) (edge : IsEdge s) (names : Parens Name (advance s) (ns : Array Token).toList t) :
      Return lexical site s (.finish site (some ((token s).text == "ok")) (ns.map ((none,·)))) t
  | transfer (lex : lexical = true) (no : ¬IsEdge s) (target : Path s n u) (args : BoundRoles u bs t) :
      Return lexical site s (.forward n bs) t

inductive Exchange (site : Token) (s : Cursor) : Action → Cursor → Prop
  | write (op : (token s).text = "(") (buffer : Name (advance s) b u) (comma : (token u).text = ",")
      (value : Word (advance u) (tok,idx) v) (sep : (token v).text = ",") (operand : Name (advance v) x w)
      (cl : (token w).text = ")") (policy : (token (advance w)).text = "else")
      (first : (token (advance (advance w))).text = "{") (last : (token (advance (advance (advance w)))).text = "}") :
      Exchange site s (.exchange site b idx x) (advance (advance (advance (advance w))))

def Shared (lexical : Bool) (s : Cursor) := lexical = false ∧ (token s).text = "both"

inductive Call (child : BodyRule) (lexical : Bool) (target : Token) (s : Cursor) : Action → Cursor → Prop
  | shared (args : BoundRoles s bs u) (policy : Shared lexical u) (yes : child (advance u) a v)
      (no : (token v).text ≠ "else") : Call child lexical target s (.call target bs a none (some (token u))) v
  | split (args : BoundRoles s bs u) (policy : ¬ Shared lexical u) (yes : child u a v)
      (kw : (token v).text = "else") (no : child (advance v) b t) :
      Call child lexical target s (.call target bs a (some b) none) t

private theorem names_iff : Reads (Vive.Surface.Parser.parens Vive.Surface.identifier) s xs t ↔
    Parens Name s xs.toList t := Declarations.namesInParens_iff

theorem return_iff : Reads (returning lex site) s a t ↔ Return lex site s a t := by
  simp [returning,reads_ite,results_iff,names_iff,reference_iff,bindings_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨yes,(⟨edge,ns,vals,rfl⟩ | ⟨ne,err,n,u,target,bs,args,rfl⟩)⟩ | ⟨raw,vs,values,rfl⟩)
    · exact .exit yes edge vals
    · exact .transfer yes (by simp [IsEdge,ne,err]) target args
    · exact .roles raw values
  · intro h
    cases h with
    | roles raw values => exact .inr ⟨raw,_,values,rfl⟩
    | exit lex edge names => exact .inl ⟨lex,.inl ⟨edge,_,names,rfl⟩⟩
    | transfer lex no target args =>
      obtain ⟨a,b⟩ := not_or.mp no
      exact .inl ⟨lex,.inr ⟨a,b,_,_,target,_,args,rfl⟩⟩

theorem exchange_iff : Reads (exchange site) s a t ↔ Exchange site s a t := by
  simp [exchange,Declarations.name_iff,-reads_identifier,word_iff,Prod.exists,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨op,b,u,name,sep,tok,idx,v,num,comma,x,w,val,cl,policy,open_,close,rfl,rfl⟩
    exact .write op name sep num comma val cl policy open_ close
  · rintro ⟨op,n,sep,num,comma,val,cl,policy,open_,close⟩
    exact ⟨op,_,_,n,sep,_,_,_,num,comma,_,_,val,cl,policy,open_,close,rfl,rfl⟩

theorem call_iff : Reads (call lexical name p) s a t ↔ Call (Reads p) lexical name s a t := by
  simp [call,bindings_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨bs,u,args,(⟨raw,kw,x,v,yes,no,rfl,rfl⟩ | ⟨other,x,v,yes,kw,y,no,rfl⟩)⟩
    · exact .shared args ⟨raw,kw⟩ yes no
    · exact .split args (by simpa [Shared] using other) yes kw no
  · intro h
    cases h with
    | shared args policy yes no => exact ⟨_,_,args,.inl ⟨policy.1,policy.2,_,_,yes,no,rfl,rfl⟩⟩
    | split args policy yes kw no => exact ⟨_,_,args,.inr ⟨by simpa [Shared] using policy,_,_,yes,kw,_,no,rfl⟩⟩

theorem Return.span (h : Return lex site s a t) : Span s t := by
  cases h with
  | roles _ vs => exact vs.span (fun v => v.span)
  | exit _ _ vs => exact Span.advance.trans (vs.span (fun v => v.span))
  | transfer _ _ target args => exact target.span.1.trans args.span

theorem Exchange.span (h : Exchange site s a t) : Span s t := by
  obtain ⟨_,b,_,idx,_,x,_⟩ := h
  have header := ((Span.advance.trans b.span).trans .advance).trans idx.span
  have value := (header.trans .advance).trans x.span
  exact (((value.trans .advance).trans .advance).trans .advance).trans .advance

theorem Call.span (h : Call child lex name s a t) (move : Advancing child) : Span s t := by
  cases h with
  | shared args _ yes => exact (args.span.trans .advance).trans (move yes)
  | split args _ yes _ no => exact ((args.span.trans (move yes)).trans .advance).trans (move no)

theorem Call.map (h : Call raw lex n s a t) (f : ∀ s xs t, raw s xs t → rule s xs t) :
    Call rule lex n s a t := by
  cases h with
  | shared args policy yes no => exact .shared args policy (f _ _ _ yes) no
  | split args policy yes kw no => exact .split args policy (f _ _ _ yes) kw (f _ _ _ no)

end ViveProofs.Parser.Operations
