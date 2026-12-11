-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Members
import ViveProofs.Parser.Declarations.Names
import ViveProofs.Parser.TypeSyntax

/-! Monomorphic record and sum declarations. Both require at least one
member and distinct names. A variant is nullary or carries a nonempty
payload type list. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token TypeRef DeclValue typeRef validName)
open Vive.Surface.Parser (parseField parseVariant parseRecord parseSum adjacentNames)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional many)
local infixr:60 " ⋅ " => Rule.seq

inductive Field (s : Cursor) : Array (Token × TypeRef) → Cursor → Prop
  | typed (private_ : (token s).text ≠ "pub") (name : Named s (token s).text)
      (more : MoreNames (advance s) ns.toList u)
      (colon : (token u).text = ":") (ty : TypeForm (advance u) a v)
      (semi : (token v).text = ";") : Field s ((#[token s] ++ ns).map (fun n => (n,a))) (advance v)

inductive Payload (s : Cursor) : Array TypeRef → Cursor → Prop
  | nullary (end_ : (token s).text ≠ "(") : Payload s #[] s
  | types (op : (token s).text = "(") (start : (token (advance s)).text ≠ ")")
      (body : Separated TypeForm (advance s) ts.toList u) (cl : (token u).text = ")") :
      Payload s ts (advance u)

inductive Variant (s : Cursor) : (Token × Array TypeRef) → Cursor → Prop
  | tagged (name : Named s (token s).text) (tag : (token s).text ≠ "_")
      (args : Payload (advance s) ts u) : Variant s (token s,ts) u

theorem field_iff (s x t) : Reads parseField s x t ↔ Field s x t := by
  simp [parseField,adjacentNames,manyWhile_iff locatedName_iff,typeRef_iff,reads_ite,and_assoc,exists_and_left,-Array.map_append]
  constructor
  · rintro ⟨notPub,id,ns,u,more,colon,ty,v,ct,semi,rfl,rfl⟩
    exact .typed notPub id more colon ct semi
  · rintro ⟨notPub,id,more,colon,ct,semi⟩
    exact ⟨notPub,id,_,_,more,colon,_,_,ct,semi,rfl,rfl⟩

private theorem typeList_iff : Reads (Vive.Surface.Parser.commaList typeRef) s xs t ↔
    Separated TypeForm s xs.toList t := by
  rw [commaList_iff]
  exact ⟨fun h => h.map (fun _ _ _ => typeRef_iff.mp), fun h => h.map (fun _ _ _ => typeRef_iff.mpr)⟩

theorem variant_iff (s x t) : Reads parseVariant s x t ↔ Variant s x t := by
  simp [parseVariant,typeList_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨id,tag,(⟨end_,rfl,rfl⟩ | ⟨op,start,ys,u,body,cl,rfl,rfl⟩)⟩
    · exact .tagged id tag (.nullary end_)
    · exact .tagged id tag (.types op start body cl)
  · rintro ⟨id,tag,args⟩
    refine ⟨id,tag,?_⟩
    cases args with
    | nullary end_ => exact .inl ⟨end_,rfl,rfl⟩
    | types op start body cl => exact .inr ⟨op,start,_,_,body,cl,rfl,rfl⟩

inductive DataDecl (commas : Bool) (r : Cursor → β → Cursor → Prop) (expand : Array β → Array (Token × α))
    (ctor : Array (Token × α) → DeclValue) (s : Cursor) : DeclValue → Cursor → Prop
  | defined (body : Members r expand commas s xs.toList t) (nonempty : xs.toList ≠ []) :
      DataDecl commas r expand ctor s (ctor xs) t

abbrev RecordDecl := DataDecl false Field Array.flatten DeclValue.record
abbrev SumDecl := DataDecl true Variant id DeclValue.sum

private theorem data_iff {ctor : Array (Token × α) → DeclValue} : DataDecl c r expand ctor s v t ↔ (token s).text ≠ "[" ∧
    ∃ xs u, Members r expand c s xs.toList u ∧ xs.isEmpty = false ∧ ctor xs = v ∧ u = t := by
  constructor
  · rintro ⟨body,n⟩
    have op : (token s).text = "{" := by cases body; assumption
    exact ⟨by simp [op],_,_,body,by simpa using n,rfl,rfl⟩
  · rintro ⟨_,xs,_,body,n,rfl,rfl⟩
    exact .defined body (by simpa using n)

theorem record_iff : Reads (parseRecord name) s value t ↔ RecordDecl s value t := by
  simp [parseRecord, RecordDecl, data_iff, members_iff field_iff, reads_ite, and_assoc, exists_and_left]

theorem sum_iff : Reads (parseSum name) s value t ↔ SumDecl s value t := by
  simp [parseSum, SumDecl, data_iff, members_iff variant_iff, reads_ite, and_assoc, exists_and_left]

theorem Field.span (f : Field s x t) : Span s t := by
  obtain ⟨_,_,more,_,ty,_⟩ := f
  exact (((Span.advance.trans (more.span (fun n => n.span))).trans .advance).trans ty.span.1).trans .advance

theorem Payload.span (h : Payload s ts t) : Span s t := by
  cases h with
  | nullary => exact .refl
  | types _ _ body => exact (Span.advance.trans (body.span (fun a => a.span.1))).trans .advance

theorem Variant.span (h : Variant s x t) : Span s t := by
  obtain ⟨_,_,payload⟩ := h
  exact Span.advance.trans payload.span

theorem DataDecl.span (h : DataDecl c r expand ctor s v t) (ok : Framed r) : Span s t := by
  obtain ⟨body,_⟩ := h
  exact body.span ok

private def fieldShape := Rule.token "IDENT" ⋅ many (Rule.token "IDENT") ⋅ literal ":" ⋅ ref "type" ⋅ literal ";"
private def payloadShape := literal "(" ⋅ itemsShape (ref "type") ⋅ literal ")"
private def variantShape := Rule.token "IDENT" ⋅ optional payloadShape

private def declShape (kw : String) (body : Rule) :=
  literal kw ⋅ Rule.token "IDENT" ⋅ literal "{" ⋅ body ⋅ literal "}"

private def recordShape := declShape "record" (many (ref "field"))
private def sumShape := declShape "sum" (variantList (ref "variant"))

def dataShapes : Rules := [("field",fieldShape),("variant",variantShape),
  ("record-decl",recordShape),("sum-decl",sumShape)]

theorem Field.syntax (h : Field s x t) (rules : Supplies g dataShapes)
    (types : Supplies g typeShapes) (plain : PlainNames s) : Syntax g (ref "field") s t := by
  obtain ⟨_,id,more,col,ty,semi⟩ := h
  have names := more.syntax (g := g) plain.advance
  have tail_ := ty.grammar types (plain.advance.span (more.span (fun n => n.span))).advance
  exact ((Syntax.ident (plain _ id)).seq (names.seq ((Syntax.literal col).seq (tail_.seq
    (Syntax.literal semi))))).grant (rules "field" fieldShape (by simp [dataShapes]))

private theorem Payload.syntax (h : Payload s ts t)
    (types : Supplies g typeShapes) (plain : PlainNames s) : Syntax g (optional payloadShape) s t := by
  cases h with
  | nullary => exact .absent
  | types op _ body cl =>
    have terms := body.syntax (fun a => a.span.1) (fun a => a.grammar types) plain.advance
    exact ((Syntax.literal op).seq (terms.seq (Syntax.literal cl))).present

theorem Variant.syntax (h : Variant s x t) (rules : Supplies g dataShapes)
    (types : Supplies g typeShapes) (plain : PlainNames s) : Syntax g (ref "variant") s t := by
  obtain ⟨id,_,payload⟩ := h
  exact ((Syntax.ident (plain _ id)).seq (payload.syntax types plain.advance)).grant
    (rules "variant" variantShape (by simp [dataShapes]))

theorem RecordDecl.syntax (h : RecordDecl (advance (advance s)) value t)
    (rules : Supplies g dataShapes) (types : Supplies g typeShapes) (plain : PlainNames s)
    (kw : (token s).text = "record") (name : validName (token (advance s)).text) :
    Syntax g (ref "record-decl") s t := by
  obtain ⟨⟨op,body,ordered,_,cl⟩,_⟩ := h
  have fields := body.fields (fun x => x.span) (fun x => x.syntax rules types) plain.advance.advance.advance
  exact ((Syntax.literal kw).seq ((Syntax.ident name).seq ((Syntax.literal op).seq (fields.seq (Syntax.literal cl))))).grant
    (rules "record-decl" recordShape (by simp [dataShapes]))

theorem SumDecl.syntax (h : SumDecl (advance (advance s)) value t)
    (rules : Supplies g dataShapes) (types : Supplies g typeShapes) (plain : PlainNames s)
    (kw : (token s).text = "sum") (name : validName (token (advance s)).text) :
    Syntax g (ref "sum-decl") s t := by
  obtain ⟨⟨op,body,ordered,_,cl⟩,n⟩ := h
  rw [←ordered] at n
  have terms := body.variants (fun x => x.span) (fun x => x.syntax rules types) plain.advance.advance.advance n
  exact ((Syntax.literal kw).seq ((Syntax.ident name).seq ((Syntax.literal op).seq (terms.seq (Syntax.literal cl))))).grant
    (rules "sum-decl" sumShape (by simp [dataShapes]))

end ViveProofs.Parser.Declarations
