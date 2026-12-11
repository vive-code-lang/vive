-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Declarations.Items

/-! The import and declaration sections of a value module. The import
section ends at the first other token. The declarations end at the
sentinel. Their names are distinct, including grouped projections and
the implicit Bool name. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token ImportDecl ModuleRole Decl)
open Vive.Surface.Frame (Pending)
open Vive.Surface.Parser (readImports importStep readItems itemStep)
open Grammar (Supplies)
open Grammar.Rule (many ref)
open Std (HashSet)

abbrev Imports := Series (fun s => (token s).text = "import") Import
abbrev Items (forms : BodyRules) path role := Series (fun s => (token s).text ≠ "<eof>") (Item forms path role)

def declaredNames (decls : List Decl) := decls.flatMap namesOf
def Distinct (decls : List Decl) := ("Bool" :: declaredNames decls).Nodup
def Plain (decls : List Decl) := ∀ d ∈ decls, OrdinaryValue d.value

def initialPlaces (file : Option String) : Pending := {unit := {file},ordinary := true}

private theorem import_published : Publishes (importStep file false) Import (fun a _ b => a = b) := by
  intro a s v b t
  simp [importStep,import_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨x,read,rfl,rfl⟩; exact ⟨x,rfl,read,rfl⟩
  · rintro ⟨x,rfl,read,rfl⟩; exact ⟨x,read,rfl,rfl⟩

private theorem same_updates : Updates (fun a _ b => a = b) a xs b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons e _ ih => exact e.trans ih
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih

theorem imports_iff : Reads (readImports file false) s (xs,places) t ↔
    Imports s xs.toList t ∧ initialPlaces file = places := by
  unfold readImports
  rw [collect_visible import_published,same_updates]
  simp only [beq_iff_eq,Imports,initialPlaces]

private abbrev State := Pending × HashSet String

private def Link (a : State) (decl : Decl) (b : State) := a.1 = b.1 ∧ Claims a.2 (namesOf decl) b.2

private theorem item_published : Publishes (itemStep path role false scalar) (Item parserBodies path role) Link := by
  rintro ⟨places,used⟩ s v ⟨next,after⟩ t
  simp [itemStep,item_iff,Prod.exists,and_assoc,exists_and_left,Link]
  constructor
  · rintro ⟨x,read,a,claims,rfl,rfl,rfl⟩; exact ⟨x,rfl,read,rfl,claims⟩
  · rintro ⟨x,rfl,read,rfl,claims⟩; exact ⟨x,read,_,claims,rfl,rfl,rfl⟩

private theorem update_iff : Updates Link a ds b ↔ a.1 = b.1 ∧ Claims a.2 (declaredNames ds) b.2 := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl,.nil⟩
    | cons l _ ih => exact ⟨l.1.trans ih.1,l.2.append ih.2⟩
  · rintro ⟨places,claims⟩
    induction ds generalizing a with
    | nil =>
      cases a; cases b; cases claims; cases places; exact .nil
    | cons x xs ih =>
      obtain ⟨mid,head,tail⟩ := claims.split
      exact Updates.cons (mid := (a.1,mid)) ⟨rfl,head⟩ (ih places tail)

private theorem distinct_iff : (∃ used, Claims {"Bool"} (declaredNames xs) used) ↔ Distinct xs := by
  constructor
  · rintro ⟨_,claims⟩
    have all := (Claims.cons (seen := ∅) (x := "Bool") (by simp) claims).fresh.1
    exact all
  · intro distinct_
    have all : Fresh ∅ ("Bool" :: declaredNames xs) := ⟨distinct_,by simp⟩
    cases all.claims with | cons _ tail => exact ⟨_,tail⟩

theorem items_iff : Reads (readItems path role false places) s (ds,rest) t ↔
    Items parserBodies path role s ds.toList t ∧ Distinct ds.toList ∧ places = rest := by
  simp [readItems,collect_visible item_published,update_iff,Prod.exists,and_assoc,exists_and_left,Items]
  constructor
  · rintro ⟨_,body,claims,rfl,eq⟩; exact ⟨body,distinct_iff.mp claims,eq⟩
  · rintro ⟨body,distinct_,eq⟩; exact ⟨_,body,distinct_iff.mpr distinct_,rfl,eq⟩

theorem Imports.span (h : Imports s xs t) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ head _ ih => exact head.span.trans ih

theorem Imports.syntax (h : Imports s xs t) (ok : Supplies g declShapes) (plain : PlainNames s) :
    Syntax g (many (ref "import-decl")) s t := by
  induction h with
  | stop => exact .none
  | next _ head _ ih =>
    exact (head.syntax (decl_rules ok).2.1 (decl_types ok) plain).more (ih (plain.span head.span))

theorem Items.eof (h : Items parserBodies path role s xs t) : (token t).text = "<eof>" := by simpa using h.end_

theorem Items.span (h : Items parserBodies path role s xs t) (plain : Plain xs) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ head _ ih =>
    obtain ⟨proc,tail⟩ := List.forall_mem_cons.mp plain
    have first := head.span proc.unframed
    exact first.trans (ih tail)

/-- The grammar production of one reader result, interpreted in any
    cursor reached from the beginning of the module. -/
def ProjectionAt (g : Grammar.Rules) (path : String) (start : Cursor) (d : Decl) :=
  ∀ {u v}, Span start u → Item parserBodies path .source u d v → Span u v ∧ Syntax g (ref "declaration") u v

theorem Items.project (h : Items parserBodies path .source s xs t)
    (before : Span start s) (view : ∀ d ∈ xs, ProjectionAt g path start d) :
    Syntax g (many (ref "declaration")) s t := by
  induction h with
  | stop => exact .none
  | next _ head _ ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp view
    obtain ⟨span,decl⟩ := first before head
    exact decl.more (ih (before.trans span) tail)

theorem projection_plain (ok : OrdinaryValue d.value) (forms : Supplies g declShapes)
    (blocks : Blocks g s) (plain : PlainNames s) (mode : s.logicalFrame = false) : ProjectionAt g path s d := by
  intro u v before item
  exact ⟨item.span ok.unframed,item.syntax ok (blocks.at_ before) forms (plain.span before) (before.logical.trans mode)⟩

theorem Items.syntax (h : Items parserBodies path .source s xs t) (forms : Supplies g declShapes)
    (ordinary : Plain xs) (blocks : Blocks g s) (plain : PlainNames s) (mode : s.logicalFrame = false) :
    Syntax g (many (ref "declaration")) s t :=
  h.project .refl (fun d member => projection_plain (ordinary d member) forms blocks plain mode)

end ViveProofs.Parser.Declarations
