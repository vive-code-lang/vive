-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Declarations.Names
import ViveProofs.Parser.TypeSyntax

/-! Explicit access modes and optional contracts on function inputs.
An origin belongs to a typed input. Every public input has a contract. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor ParamMode ParamDecl)
open Vive.Surface.Parser (parseMode parseParamGroup parseParams)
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

abbrev MoreNames := Series (fun s => Vive.Surface.validName (token s).text) LocatedName

inductive ParamGroup (pub : Bool) (s : Cursor) : Array ParamDecl → Cursor → Prop
  | inferred (access : Access s mode name) (ident : Named name (token name).text)
      (more : MoreNames (advance name) ns.toList u)
      (private_ : pub = false) (end_ : (token u).text ≠ ":") :
      ParamGroup pub s ((#[token name] ++ ns).map fun n => ⟨n,mode,none,none⟩) u
  | explicit (access : Access s mode name) (ident : Named name (token name).text)
      (more : MoreNames (advance name) ns.toList u)
      (colon : (token u).text = ":") (contract : TypeForm (advance u) ty v)
      (parent : Origin v origin t) :
      ParamGroup pub s ((#[token name] ++ ns).map fun n => ⟨n,mode,some ty,origin⟩) t

inductive Parameters (pub : Bool) (s : Cursor) : Array ParamDecl → Cursor → Prop
  | grouped {xs : Array (Array ParamDecl)} (groups : Parens (ParamGroup pub) s xs.toList t) :
      Parameters pub s xs.flatten t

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

theorem paramGroup_iff : Reads (parseParamGroup pub) s ps t ↔ ParamGroup pub s ps t := by
  simp [parseParamGroup, mode_iff, manyWhile_iff locatedName_iff, typeRef_iff, reads_ite, and_assoc, exists_and_left, -Array.map_append]
  constructor
  · rintro ⟨m,u,mode,id,ns,w,more,(⟨end_,priv,rfl,rfl⟩ | ⟨colon,ty,v,ct,origin⟩)⟩
    · exact .inferred mode id more priv end_
    · rcases origin with ⟨end_,rfl,rfl⟩ | ⟨at_,name,rfl,rfl⟩
      · exact .explicit mode id more colon ct (.none end_)
      · exact .explicit mode id more colon ct (.named at_ name)
  · intro h
    cases h with
    | inferred a id more priv end_ => exact ⟨_,_,a,id,_,_,more,.inl ⟨end_,priv,rfl,rfl⟩⟩
    | explicit a id more colon ct parent =>
      refine ⟨_,_,a,id,_,_,more,.inr ⟨colon,_,_,ct,?_⟩⟩
      cases parent with
      | none end_ => exact .inl ⟨end_,rfl,rfl⟩
      | named at_ name => exact .inr ⟨at_,name,rfl,rfl⟩

theorem params_iff : Reads (parseParams pub) s ps t ↔ Parameters pub s ps t := by
  simp only [parseParams, reads_bind, parens_iff, reads_pure]
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact .grouped (h.map (fun _ _ _ => paramGroup_iff.mp))
  · rintro ⟨h⟩
    exact ⟨_,_,h.map (fun _ _ _ => paramGroup_iff.mpr),rfl,rfl⟩

theorem Access.span (h : Access s mode t) : Span s t := by
  cases h <;> first | exact .refl | exact .advance

theorem Origin.span (h : Origin s origin t) : Span s t := by
  cases h with
  | none => exact .refl
  | named => exact Span.advance.trans .advance

theorem ParamGroup.span (h : ParamGroup pub s ps t) : Span s t := by
  cases h with
  | inferred a _ more => exact (a.span.trans .advance).trans (more.span (fun n => n.span))
  | explicit a _ more _ ct parent =>
    have names := (a.span.trans .advance).trans (more.span (fun n => n.span))
    exact ((names.trans .advance).trans ct.span.1).trans parent.span

theorem Parameters.span (h : Parameters pub s ps t) : Span s t := by
  obtain ⟨groups⟩ := h
  exact groups.span (fun p => p.span)

private def originShape := literal "@" ⋅ Rule.token "IDENT"
private def typedShape := literal ":" ⋅ ref "type" ⋅ optional originShape
private def paramShape := optional (ref "mode") ⋅ Rule.token "IDENT" ⋅ Rule.many (Rule.token "IDENT") ⋅ optional typedShape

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

theorem MoreNames.syntax (h : MoreNames s ns t) (plain : PlainNames s) :
    Syntax g (Rule.many (Rule.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | next _ first _ ih => exact (first.syntax plain).more (ih (plain.span first.span))

theorem ParamGroup.syntax (h : ParamGroup pub s ps t)
    (forms : Supplies g paramShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (ref "argument") s t := by
  apply Syntax.grant (ok := forms "argument" paramShape (by simp [paramShapes]))
  cases h with
  | inferred a id more =>
    have here := plain.span a.span
    exact (a.syntax forms).seq ((Syntax.ident (here _ id)).seq ((more.syntax here.advance).seq .absent))
  | explicit a id more colon ct parent =>
    have here := plain.span a.span
    have after := (here.advance.span (more.span (fun n => n.span))).advance
    have contract := (ct.grammar types after).seq (parent.syntax (after.span ct.span.1))
    exact (a.syntax forms).seq ((Syntax.ident (here _ id)).seq
      ((more.syntax here.advance).seq ((Syntax.literal colon).seq contract).present))

theorem params_syntax (h : Parameters pub s ps t)
    (forms : Supplies g paramShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g paramsShape s t := by
  obtain ⟨groups⟩ := h
  rename_i xs
  generalize xs.toList = ys at groups
  cases groups with
  | empty op cl => exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal cl))
  | items op _ body cl =>
    have args := body.syntax (fun p => p.span) (fun p => p.syntax forms types) plain.advance
    exact (Syntax.literal op).seq
      ((args.grant (forms "arguments" _ (by simp [paramShapes]))).present.seq (Syntax.literal cl))

end ViveProofs.Parser.Declarations
