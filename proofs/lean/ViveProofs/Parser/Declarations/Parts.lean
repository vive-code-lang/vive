-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import ViveProofs.Parser.Declarations.Definitions
import ViveProofs.Text.Qualified

/-! Component readers for imports, resources, projection groups and
package implementations. Optional names retain their located tokens.
A default import alias is the final component of the qualified path. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor ImportDecl DeclValue block)
open Vive.Surface.Parser (importDecl parseResource parseProjection implementation)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional)
local infixr:60 " ⋅ " => Rule.seq

inductive Label (mark : String) (s : Cursor) : Option Token → Cursor → Prop
  | absent (no : (token s).text ≠ mark) : Label mark s none s
  | given (kw : (token s).text = mark) (name : LocatedName (advance s) n t) : Label mark s (some n) t

inductive Import (s : Cursor) : ImportDecl → Cursor → Prop
  | named (kw : (token s).text = "import") (name : Path (advance s) path u)
      (alias : Label "as" u n v) (semi : (token v).text = ";") :
      Import s ⟨path,n.getD {path with text := (path.text.splitOn ".").getLast?.getD ""}⟩ (advance v)

inductive Resource (s : Cursor) : DeclValue → Cursor → Prop
  | named (fin : Label "using" s n t) (semi : (token t).text = ";") : Resource s (.resource n) (advance t)

inductive Projection (s : Cursor) : DeclValue → Cursor → Prop
  | group (kw : (token s).text = "core") (op : (token (advance s)).text = "{")
      (members : Separated LocatedName (advance (advance s)) names.toList u) (cl : (token u).text = "}")
      (arrow : (token (advance u)).text = "->") (ty : TypeForm (advance (advance u)) a v)
      (semi : (token v).text = ";") : Projection s (.projection names a) (advance v)

inductive Implementation (forms : BodyRules) (s : Cursor) : (Token × DeclValue × Option Token) → Cursor → Prop
  | defined (kw : (token s).text = "implements") (name : LocatedName (advance s) n u)
      (params : Parens LocatedName u ns.toList v) (body : forms.block v stmts t) :
      Implementation forms s (n,.implements ns stmts,some (token v)) t

theorem import_iff : Reads importDecl s imp t ↔ Import s imp t := by
  simp [importDecl,Text.short_eq,reference_iff,locatedName_iff,-reads_identifier,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,p,u,path,(⟨no,semi,rfl,rfl⟩ | ⟨as_,n,v,name,semi,rfl,rfl⟩)⟩
    · exact .named kw path (.absent no) semi
    · exact .named kw path (.given as_ name) semi
  · rintro ⟨kw,path,alias,semi⟩
    refine ⟨kw,_,_,path,?_⟩
    cases alias with
    | absent no => exact .inl ⟨no,semi,rfl,rfl⟩
    | given as_ name => exact .inr ⟨as_,_,_,name,semi,rfl,rfl⟩

theorem resource_iff : Reads (parseResource n) s val t ↔ Resource s val t := by
  simp [parseResource,locatedName_iff,-reads_identifier,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,semi,rfl,rfl⟩ | ⟨kw,name,u,id,semi,rfl,rfl⟩)
    · exact .named (.absent no) semi
    · exact .named (.given kw id) semi
  · rintro ⟨fin,semi⟩
    cases fin with
    | absent no => exact .inl ⟨no,semi,rfl,rfl⟩
    | given kw id => exact .inr ⟨kw,_,_,id,semi,rfl,rfl⟩

theorem projection_iff : Reads parseProjection s val t ↔ Projection s val t := by
  simp [parseProjection,names_iff,typeRef_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,op,names,u,members,cl,arrow,a,v,ty,semi,rfl,rfl⟩
    exact .group kw op members cl arrow ty semi
  · rintro ⟨kw,op,members,cl,arrow,ty,semi⟩
    exact ⟨kw,op,_,_,members,cl,arrow,_,_,ty,semi,rfl,rfl⟩

theorem implementation_iff : Reads implementation s item t ↔ Implementation parserBodies s item t := by
  simp [implementation,locatedName_iff,-reads_identifier,namesInParens_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,n,u,name,ns,v,ps,stmts,body,rfl⟩
    exact .defined kw name ps body
  · rintro ⟨kw,name,ps,body⟩
    exact ⟨kw,_,_,name,_,_,ps,_,body,rfl⟩

theorem Label.span (h : Label w s n t) : Span s t := by
  cases h with
  | absent => exact .refl
  | given _ n => exact Span.advance.trans n.span

theorem Import.span (h : Import s imp t) : Span s t := by
  obtain ⟨_,name,alias,_⟩ := h
  exact ((Span.advance.trans name.span.1).trans alias.span).trans .advance

theorem Resource.span (h : Resource s val t) : Span s t := by
  obtain ⟨fin,_⟩ := h
  exact fin.span.trans .advance

theorem Projection.span (h : Projection s val t) : Span s t := by
  obtain ⟨_,_,members,_,_,ty,_⟩ := h
  have start := (Span.advance.trans .advance).trans (members.span (fun a => a.span))
  exact (((start.trans .advance).trans .advance).trans ty.span.1).trans .advance

theorem Implementation.span (h : Implementation parserBodies s item t) : Span s t := by
  obtain ⟨_,n,ps,read⟩ := h
  have start := (Span.advance.trans n.span).trans (ps.span (fun a => a.span))
  exact start.trans (readBlock_framed read)

private def ident := Rule.token "IDENT"
private def labelShape (w : String) := optional (literal w ⋅ ident)
private def importShape := literal "import" ⋅ ref "path" ⋅ labelShape "as" ⋅ literal ";"
private def resourceShape := literal "resource" ⋅ ident ⋅ labelShape "using" ⋅ literal ";"
private def projectionShape := literal "core" ⋅ literal "{" ⋅ itemsShape ident ⋅ literal "}" ⋅ literal "->" ⋅ ref "type" ⋅ literal ";"
private def implementationShape := literal "implements" ⋅ ident ⋅ parensShape ident ⋅ ref "block"

def partShapes : Rules := [("import-decl",importShape), ("resource-decl",resourceShape),
  ("projection-group",projectionShape), ("package-definition",implementationShape)]

private theorem Label.syntax (h : Label w s n t) (plain : PlainNames s) : Syntax g (labelShape w) s t := by
  cases h with
  | absent => exact .absent
  | given kw n => exact ((Syntax.literal kw).seq (n.syntax plain.advance)).present

theorem Import.syntax (h : Import s imp t) (ok : Supplies g partShapes) (types : Supplies g typeShapes)
    (plain : PlainNames s) : Syntax g (ref "import-decl") s t := by
  obtain ⟨kw,name,alias,semi⟩ := h
  have fields := (name.grammar types plain.advance).seq
    ((alias.syntax (plain.advance.span name.span.1)).seq (Syntax.literal semi))
  exact ((Syntax.literal kw).seq fields).grant (ok "import-decl" importShape (by simp [partShapes]))

theorem Resource.syntax (h : Resource (advance (advance s)) val t)
    (kw : (token s).text = "resource") (name : Vive.Surface.validName (token (advance s)).text)
    (ok : Supplies g partShapes) (plain : PlainNames s) : Syntax g (ref "resource-decl") s t := by
  obtain ⟨fin,semi⟩ := h
  exact ((Syntax.literal kw).seq ((Syntax.ident name).seq
    ((fin.syntax plain.advance.advance).seq (Syntax.literal semi)))).grant
      (ok "resource-decl" resourceShape (by simp [partShapes]))

theorem Projection.syntax (h : Projection s val t) (ok : Supplies g partShapes) (types : Supplies g typeShapes)
    (plain : PlainNames s) : Syntax g (ref "projection-group") s t := by
  obtain ⟨kw,op,ms,cl,arrow,ty,semi⟩ := h
  have before := plain.advance.advance
  have names := ms.syntax (g := g) (fun a => a.span) (fun a => a.syntax) before
  have result := ty.grammar types (before.span (ms.span (fun a => a.span))).advance.advance
  have tail := (Syntax.literal cl).seq ((Syntax.literal arrow).seq (result.seq (Syntax.literal semi)))
  exact ((Syntax.literal kw).seq ((Syntax.literal op).seq (names.seq tail))).grant
    (ok "projection-group" projectionShape (by simp [partShapes]))

theorem Implementation.syntax (h : Implementation parserBodies s item t) (blocks : Blocks g s)
    (ok : Supplies g partShapes) (plain : PlainNames s) : Syntax g (ref "package-definition") s t := by
  obtain ⟨kw,n,ps,read⟩ := h
  have after := Span.advance.trans n.span
  have names := ps.syntax (g := g) (fun a => a.span) (fun a => a.syntax) (plain.span after)
  have body := blocks.braced (after.trans (ps.span (fun a => a.span))) read
  exact ((Syntax.literal kw).seq ((n.syntax plain.advance).seq (names.seq body))).grant
    (ok "package-definition" implementationShape (by simp [partShapes]))

end ViveProofs.Parser.Declarations
