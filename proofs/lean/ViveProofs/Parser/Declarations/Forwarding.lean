-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.ForwardArgs
import ViveProofs.Parser.Declarations.Functions
import ViveProofs.Parser.Declarations.Operations

/-! Full call declaration dispatch. A forwarding has a single qualified
target and distinct named scalar bindings. The two operation forms
retain the full located token slice for a subsequent role reader. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor FunctionDecl ModuleRole)
open Vive.Surface.Parser (forwardingTarget forwarded functionDecl)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref)
local infixr:60 " ⋅ " => Rule.seq

inductive Target (s : Cursor) : Token → Cursor → Prop
  | member (alias : LocatedName s a u) (dot : (token u).text = ".") (name : LocatedName (advance u) n t) :
      Target s {a with text := a.text ++ "." ++ n.text} t

theorem target_iff : Reads forwardingTarget s x t ↔ Target s x t := by
  simp [forwardingTarget,locatedName_iff,-reads_identifier,and_assoc,exists_and_left]
  constructor
  · rintro ⟨a,u,alias,dot,n,name,rfl⟩; exact .member alias dot name
  · rintro ⟨alias,dot,name⟩; exact ⟨_,_,alias,dot,_,name,rfl⟩

theorem Target.span (h : Target s x t) : Span s t := by
  obtain ⟨alias,_,name⟩ := h
  exact (alias.span.trans .advance).trans name.span

def continuationAt (s : Cursor) (i : Nat) :=
  let word := (s.tokens[i]?.map (·.text)).getD ""
  word = "{" ∨ word = "else"

inductive Redirect (forms : BodyRules) (start : Nat) (s : Cursor) : FunctionDecl → Cursor → Prop
  | operation (target : Target s n u) (close : Extent "(" ")" u i) (continuation : continuationAt u i)
      (roles : Group "(" ")" u v) (tail : Retained start v f t) : Redirect forms start s f t
  | forwarding (target : Target s n u) (close : Extent "(" ")" u i) (immediate : ¬continuationAt u i)
      (args : Bindings forms.scalar u bindings v) (semi : (token v).text = ";") :
      Redirect forms start s {body := .forwarding n bindings} (advance v)

theorem redirect_iff : Reads (forwarded start) s f t ↔ Redirect parserBodies start s f t := by
  simp [forwarded,target_iff,reads_ite,balancedEnd_iff,group_iff,retained_iff,BindingLoop.bindings_iff,
    and_assoc,exists_and_left]
  constructor
  · rintro ⟨n,u,target,i,extent,(⟨branch,v,roles,tail⟩ | ⟨first,second,args,v,bs,semi,rfl,rfl⟩)⟩
    · exact .operation target extent branch roles tail
    · exact .forwarding target extent (by simp [continuationAt,first,second]) bs semi
  · intro h
    cases h with
    | operation target extent branch roles tail => exact ⟨_,_,target,_,extent,.inl ⟨branch,_,roles,tail⟩⟩
    | forwarding target extent no args semi =>
      simp only [continuationAt,not_or] at no
      exact ⟨_,_,target,_,extent,.inr ⟨no.1,no.2,_,_,args,semi,rfl,rfl⟩⟩

inductive Call (forms : BodyRules) (pub : Bool) (start : Nat) (role : ModuleRole) (s : Cursor) : FunctionDecl → Cursor → Prop
  | redirect (eq : (token s).text = "=") (rest : Redirect forms start (advance s) f t) : Call forms pub start role s f t
  | lexical (no : (token s).text ≠ "=") (binders : Binders role s bs u)
      (dispatch : Routes bs u true) (tail : LexicalTail start u f t) : Call forms pub start role s f t
  | value (body : Procedure forms pub role s f t) : Call forms pub start role s f t

theorem call_iff : Reads (functionDecl pub start role) s f t ↔ Call parserBodies pub start role s f t := by
  simp [functionDecl,redirect_iff,binders_iff,route_iff,lexicalTail_iff,signature_iff,definition_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,bs,u,bind,(⟨route,h,v,sig,body⟩ | ⟨dispatch,tail⟩)⟩ | ⟨eq,rest⟩)
    · exact .value (.ordinary no bind route sig body)
    · exact .lexical no bind dispatch tail
    · exact .redirect eq rest
  · intro h
    cases h with
    | redirect eq rest => exact .inr ⟨eq,rest⟩
    | lexical no bind route tail => exact .inl ⟨no,_,_,bind,.inr ⟨route,tail⟩⟩
    | value proc =>
      obtain ⟨no,bind,route,sig,body⟩ := proc
      exact .inl ⟨no,_,_,bind,.inl ⟨route,_,_,sig,body⟩⟩

theorem Redirect.span (h : Redirect parserBodies start s f t) : Span s t := by
  cases h with
  | operation target _ _ roles tail => exact (target.span.trans roles.span).trans tail.span
  | forwarding target _ _ args => exact (target.span.trans (args.span scalar_span)).trans .advance

theorem Call.span (h : Call parserBodies pub start role s f t) : Span s t := by
  cases h with
  | redirect _ rest => exact Span.advance.trans rest.span
  | lexical _ binders _ tail => exact binders.span.trans tail.span
  | value body => exact body.span

private def targetShape := Rule.token "IDENT" ⋅ literal "." ⋅ Rule.token "IDENT"
private def forwardingShape := Rule.token "IDENT" ⋅ literal "=" ⋅ targetShape ⋅ parensShape (ref "literal-binding") ⋅ literal ";"

def forwardingShapes := ("forwarding-decl",forwardingShape) :: argumentShapes

private theorem Target.syntax (h : Target s n t) (plain : PlainNames s) : Syntax g targetShape s t := by
  obtain ⟨a,dot,n⟩ := h
  exact (a.syntax plain).seq ((Syntax.literal dot).seq (n.syntax (plain.span a.span).advance))

/-- The value parser has consumed and validated the complete form.
An operation's role parser runs separately on the retained slice. -/
def Immediate (f : FunctionDecl) : Prop :=
  match f.body with
  | .framed .. | .operation .. => False
  | _ => True

theorem Call.syntax (c : Call parserBodies pub start role u f t) (src : role ≠ .interface)
    (name : LocatedName s n u) (immediate : Immediate f) (blocks : Blocks g u)
    (rules : Supplies g functionShapes) (bindings : Supplies g forwardingShapes)
    (plain : PlainNames s) (mode : s.logicalFrame = false) :
    Syntax g (ref "function") s t ∨ Syntax g (ref "forwarding-decl") s t := by
  cases c with
  | value proc => exact .inl (proc.syntax src name blocks rules plain)
  | lexical _ _ _ tail => rw [tail.tokens] at immediate; exact immediate.elim
  | redirect eq rest =>
    cases rest with
    | operation _ _ _ _ tail => rw [tail.2] at immediate; exact immediate.elim
    | forwarding target _ _ args semi =>
      have before := name.span.trans .advance
      have after := before.trans target.span
      have argRules : Supplies g argumentShapes := fun n r mem => bindings n r (List.mem_cons_of_mem _ mem)
      have values := ((Bindings.literal (after.logical.trans mode)).mp args).syntax argRules (plain.span after)
      have callee := target.syntax (g := g) (plain.span before)
      exact .inr <| ((name.syntax plain).seq ((Syntax.literal eq).seq (callee.seq (values.seq (Syntax.literal semi))))).grant
        (bindings "forwarding-decl" forwardingShape (by simp [forwardingShapes]))

end ViveProofs.Parser.Declarations
