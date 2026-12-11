-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Signatures
import ViveProofs.Parser.Declarations.BodyRules

/-! Endings for ordinary functions. The header can precede a provider
binding, a bare signature or a value body. Each body retains both
boundary tokens. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token FunctionDecl block)
open Vive.Surface.Parser (providerArgs definition)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional)
local infixr:60 " ⋅ " => Rule.seq

inductive ProviderArgs (s : Cursor) : Array Token → Cursor → Prop
  | absent (no : (token s).text ≠ "[") : ProviderArgs s #[] s
  | provided (op : (token s).text = "[") (body : Separated LocatedName (advance s) xs.toList u)
      (cl : (token u).text = "]") : ProviderArgs s xs (advance u)

inductive Definition (forms : BodyRules) (f : FunctionDecl) (s : Cursor) : FunctionDecl → Cursor → Prop
  | provider (eq : (token s).text = "=") (target : LocatedName (advance s) n u)
      (roles : ProviderArgs u args t) (semi : (token t).text = ";") :
      Definition forms f s {f with body := .provider n args} (advance t)
  | terminator (semi : (token s).text = ";") : Definition forms f s f (advance s)
  | statements (no : (token s).text ≠ "=") (nonempty : (token s).text ≠ ";")
      (body : forms.definition s stmts t) :
      Definition forms f s {f with body := .statements stmts, bodySpan := some (token s,t.tokens[t.pos-1]!)} t

theorem providerArgs_iff : Reads providerArgs s args t ↔ ProviderArgs s args t := by
  simp [providerArgs,names_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨op,xs,u,body,cl,rfl,rfl⟩)
    · exact .absent no
    · exact .provided op body cl
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | provided op body cl => exact .inr ⟨op,_,_,body,cl,rfl,rfl⟩

theorem definition_iff : Reads (definition f) s out t ↔ Definition parserBodies f s out t := by
  simp [definition,providerArgs_iff,locatedName_iff,-reads_identifier,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,(⟨nonempty,xs,u,body,rfl,rfl⟩ | ⟨semi,rfl,rfl⟩)⟩ | ⟨eq,n,u,target,args,v,roles,semi,rfl,rfl⟩)
    · exact .statements no nonempty body
    · exact .terminator semi
    · exact .provider eq target roles semi
  · intro h
    cases h with
    | terminator semi => exact .inl ⟨by simp [semi],.inr ⟨semi,rfl,rfl⟩⟩
    | statements no empty read => exact .inl ⟨no,.inl ⟨empty,_,_,read,rfl,rfl⟩⟩
    | provider eq target roles semi => exact .inr ⟨eq,_,_,target,_,_,roles,semi,rfl,rfl⟩

theorem ProviderArgs.span (h : ProviderArgs s args t) : Span s t := by
  cases h with
  | absent => exact .refl
  | provided _ body => exact (Span.advance.trans (body.span (fun a => a.span))).trans .advance

/-- The result needed from the statement reader on the token stream of
this cursor, including its mutable occurrence metadata. -/
structure Blocks (g : Rules) (base : Cursor) : Prop where
  braced : ∀ {s stmts t}, Span base s → Reads block s stmts t → Syntax g (ref "block") s t
  definition : ∀ {s stmts t}, Span base s → Reads Vive.Surface.Parser.valueBody s stmts t →
    Syntax g (ref "block") s t ∨ Syntax g (ref "expression-body") s t

theorem Blocks.at_ (ok : Blocks g s) (h : Span s t) : Blocks g t :=
  ⟨fun span read => ok.braced (h.trans span) read,fun span read => ok.definition (h.trans span) read⟩

theorem Definition.span (h : Definition parserBodies f s out t) : Span s t := by
  cases h with
  | provider _ n args => exact ((Span.advance.trans n.span).trans args.span).trans .advance
  | terminator => exact .advance
  | statements _ _ read => exact readDefinitionBody_framed read

private def argsShape := optional (literal "[" ⋅ itemsShape (.token "IDENT") ⋅ literal "]")
private def coreShape := literal "=" ⋅ Rule.token "IDENT" ⋅ argsShape ⋅ literal ";"
def bindingShapes : Rules := [("core-binding",coreShape)]

private theorem ProviderArgs.syntax (h : ProviderArgs s args t) (plain : PlainNames s) : Syntax g argsShape s t := by
  cases h with
  | absent => exact .absent
  | provided op body cl =>
    have ids := body.syntax (g := g) (fun a => a.span) (fun a => a.syntax) plain.advance
    exact ((Syntax.literal op).seq (ids.seq (Syntax.literal cl))).present

def endings := [ref "block",ref "expression-body",literal ";",ref "core-binding"]

theorem Definition.syntax (h : Definition parserBodies f s out t) (blocks : Blocks g s)
    (rules : Supplies g bindingShapes) (plain : PlainNames s) : ∃ r ∈ endings, Syntax g r s t := by
  cases h with
  | statements _ _ read =>
    rcases blocks.definition .refl read with braced|concise
    · exact ⟨_,by simp [endings],braced⟩
    · exact ⟨_,by simp [endings],concise⟩
  | terminator semi => exact ⟨_,by simp [endings],Syntax.literal semi⟩
  | provider eq n args semi =>
    have role := args.syntax (g := g) (plain.advance.span n.span)
    have body : Syntax g coreShape s _ :=
      (Syntax.literal eq).seq ((n.syntax plain.advance).seq (role.seq (Syntax.literal semi)))
    exact ⟨_,by simp [endings],body.grant (rules "core-binding" _ (by simp [bindingShapes]))⟩

theorem Definition.bare (h : Definition parserBodies f s out t) (bare : out.body = .signature) :
    Syntax g (literal ";") s t := by
  cases h with
  | provider | statements => cases bare
  | terminator semi => exact .literal semi

end ViveProofs.Parser.Declarations
