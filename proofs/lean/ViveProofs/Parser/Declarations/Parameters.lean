-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Lists
import ViveProofs.Parser.TypeSyntax

/-! Explicit access modes and optional contracts on function inputs.
An origin belongs to a typed input. Every public input has a contract. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor ParamMode ParamDecl)
open Vive.Surface.Parser (parseMode parseParam parseParams)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional)
local infixr:60 " ⋅ " => Rule.seq

inductive Access (s : Cursor) : ParamMode → Cursor → Prop
  | value (plain : (token s).text ∉ ["view", "edit", "take"]) : Access s .value s
  | view (kw : (token s).text = "view") : Access s .view (advance s)
  | edit (kw : (token s).text = "edit") : Access s .edit (advance s)
  | take (kw : (token s).text = "take") : Access s .take (advance s)

inductive Origin (s : Cursor) : Option Token → Cursor → Prop
  | none (end_ : (token s).text ≠ "@") : Origin s none s
  | named (at_ : (token s).text = "@") (name : Named (advance s) (token (advance s)).text) :
      Origin s (some (token (advance s))) (advance (advance s))

inductive Parameter (pub : Bool) (s : Cursor) : ParamDecl → Cursor → Prop
  | inferred (access : Access s mode name) (ident : Named name (token name).text)
      (private_ : pub = false) (end_ : (token (advance name)).text ≠ ":") :
      Parameter pub s ⟨token name,mode,none,none⟩ (advance name)
  | explicit (access : Access s mode name) (ident : Named name (token name).text)
      (colon : (token (advance name)).text = ":") (contract : TypeForm (advance (advance name)) ty u)
      (parent : Origin u origin t) :
      Parameter pub s ⟨token name,mode,some ty,origin⟩ t

theorem mode_iff : Reads parseMode s m t ↔ Access s m t := by
  simp [parseMode, and_assoc]
  constructor
  · split
    all_goals simp; rintro rfl rfl
    · exact .view (by assumption)
    · exact .edit (by assumption)
    · exact .take (by assumption)
    · exact .value (by simp_all)
  · intro h
    cases h <;> simp_all

theorem param_iff : Reads (parseParam pub) s p t ↔ Parameter pub s p t := by
  simp [parseParam, mode_iff, typeRef_iff, reads_ite, and_assoc, exists_and_left]
  constructor
  · rintro ⟨m,u,mode,id,(⟨end_,priv,rfl,rfl⟩ | ⟨colon,ty,v,ct,origin⟩)⟩
    · exact .inferred mode id priv end_
    · rcases origin with ⟨end_,rfl,rfl⟩ | ⟨at_,name,rfl,rfl⟩
      · exact .explicit mode id colon ct (.none end_)
      · exact .explicit mode id colon ct (.named at_ name)
  · intro h
    cases h with
    | inferred a id priv end_ => exact ⟨_,_,a,id,.inl ⟨end_,priv,rfl,rfl⟩⟩
    | explicit a id colon ct parent =>
      refine ⟨_,_,a,id,.inr ⟨colon,_,_,ct,?_⟩⟩
      cases parent with
      | none end_ => exact .inl ⟨end_,rfl,rfl⟩
      | named at_ name => exact .inr ⟨at_,name,rfl,rfl⟩

theorem params_iff : Reads (parseParams pub) s ps t ↔ Parens (Parameter pub) s ps.toList t := by
  rw [parseParams, parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => param_iff.mp), fun h => h.map (fun _ _ _ => param_iff.mpr)⟩

theorem Access.span (h : Access s mode t) : Span s t := by
  cases h <;> first | exact .refl | exact .advance

theorem Origin.span (h : Origin s origin t) : Span s t := by
  cases h with
  | none => exact .refl
  | named => exact Span.advance.trans .advance

theorem Parameter.span (h : Parameter pub s p t) : Span s t := by
  cases h with
  | inferred a => exact a.span.trans .advance
  | explicit a _ _ ct parent => exact (((a.span.trans .advance).trans .advance).trans ct.span.1).trans parent.span

private def originShape := literal "@" ⋅ Rule.token "IDENT"
private def typedShape := literal ":" ⋅ ref "type" ⋅ optional originShape
private def paramShape := optional (ref "mode") ⋅ Rule.token "IDENT" ⋅ optional typedShape

def paramsShape := literal "(" ⋅ optional (ref "arguments") ⋅ literal ")"

def paramShapes : Rules := [
  ("mode",literal "view"), ("mode",literal "edit"), ("mode",literal "take"),
  ("argument",paramShape), ("arguments",itemsShape (ref "argument"))]

private theorem Access.syntax (a : Access s m t) (forms : Supplies g paramShapes) :
    Syntax g (optional (ref "mode")) s t := by
  cases a with
  | value => exact .absent
  | view kw | edit kw | take kw =>
    exact ((Syntax.literal kw).grant (forms _ _ (by simp [paramShapes]))).present

private theorem Origin.syntax (o : Origin s origin t) (plain : PlainNames s) :
    Syntax g (optional originShape) s t := by
  cases o with
  | none => exact .absent
  | named at_ name => exact ((Syntax.literal at_).seq (Syntax.ident (plain.advance _ name))).present

theorem Parameter.syntax (h : Parameter pub s p t)
    (forms : Supplies g paramShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (ref "argument") s t := by
  apply Syntax.grant (ok := forms "argument" paramShape (by simp [paramShapes]))
  cases h with
  | inferred a id =>
    exact (a.syntax forms).seq ((Syntax.ident ((plain.span a.span) _ id)).seq .absent)
  | explicit a id colon ct parent =>
    have here := plain.span a.span
    have after := here.advance.advance
    exact (a.syntax forms).seq ((Syntax.ident (here _ id)).seq
      ((Syntax.literal colon).seq ((ct.grammar types after).seq (parent.syntax (after.span ct.span.1)))).present)

theorem params_syntax (h : Parens (Parameter pub) s ps t)
    (forms : Supplies g paramShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g paramsShape s t := by
  cases h with
  | empty op cl => exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal cl))
  | items op _ body cl =>
    have args := body.syntax (fun p => p.span) (fun p => p.syntax forms types) plain.advance
    exact (Syntax.literal op).seq
      ((args.grant (forms "arguments" _ (by simp [paramShapes]))).present.seq (Syntax.literal cl))

end ViveProofs.Parser.Declarations
