-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Claims
import ViveProofs.Parser.Declarations.Dispatch

/-! Results and source ranges for individual value declarations. Visibility
is part of the consumed segment. Projection groups claim their member
names and carry their own production. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor Decl DeclValue ModuleRole)
open Vive.Surface.Parser (valueItem located framedFunction entries claimNames)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal optional)
local infixr:60 " ⋅ " => Rule.seq

def namesOf (d : Decl) := (entries d.name d.value).toList.map (·.text)

theorem claimNames_iff : Reads (claimNames seen names) s used t ↔
    Claims seen (names.toList.map (·.text)) used ∧ s = t := claimBy_iff

inductive Visibility (s : Cursor) : Bool → Cursor → Prop
  | public_ (kw : (token s).text = "pub") : Visibility s true (advance s)
  | private_ (kw : (token s).text ≠ "pub") : Visibility s false s

theorem visibility_iff : Reads (Vive.Surface.accept "pub") s pub t ↔ Visibility s pub t := by
  cases pub <;> simp
  · exact ⟨fun ⟨kw,e⟩ => e ▸ .private_ kw,fun h => by cases h; exact ⟨by assumption,rfl⟩⟩
  · exact ⟨fun ⟨kw,e⟩ => e ▸ .public_ kw,fun h => by cases h; exact ⟨by assumption,rfl⟩⟩

theorem Visibility.span (h : Visibility s p t) : Span s t := by
  cases h with
  | public_ => exact .advance
  | private_ => exact .refl

theorem Visibility.syntax (h : Visibility s p t) : Syntax g (optional (literal "pub")) s t := by
  cases h with
  | public_ kw => exact (Syntax.literal kw).present
  | private_ => exact .absent

inductive Item (forms : BodyRules) (path : String) (role : ModuleRole) (s : Cursor) : Decl → Cursor → Prop
  | defined (vis : Visibility s pub u) (body : Body forms path role pub s.pos u (n,v,opening) t) :
      Item forms path role s (located s.pos pub n v opening t) t

theorem item_iff : Reads (valueItem path role seen) s (d,used) t ↔
    Item parserBodies path role s d t ∧ Claims seen (namesOf d) used := by
  simp only [valueItem,reads_bind,reads_get,visibility_iff,body_iff,claimNames_iff,reads_pure,
    and_assoc,exists_and_left,exists_eq_left',Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨pub,u,vis,n,v,op,w,body,ns,claim,rfl,rfl,rfl⟩
    exact ⟨.defined vis body,claim⟩
  · rintro ⟨⟨vis,body⟩,claim⟩
    exact ⟨_,_,vis,_,_,_,_,body,_,claim,rfl,rfl,rfl⟩

def OrdinaryValue : DeclValue → Prop
  | .function f => Immediate f
  | _ => True

def Unframed : DeclValue → Prop
  | .function f => match f.body with
    | .framed .. => False
    | _ => True
  | _ => True

theorem OrdinaryValue.unframed (h : OrdinaryValue v) : Unframed v := by
  cases v <;> try trivial
  case function f =>
    cases eq : f.body <;> simp_all [OrdinaryValue,Immediate,Unframed]

private theorem from_frame (h : Vive.Surface.valueSignature? d = some decl) : ¬ Unframed decl.value := by
  simp [Vive.Surface.valueSignature?,Option.bind_eq_some] at h
  obtain ⟨proc,_,_,_,_,_,rfl⟩ := h
  exact id

theorem frame_special (h : Reads (framedFunction path) s (n,v) t) : ¬ Unframed v := by
  simp only [framedFunction,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left'] at h
  obtain ⟨f,u,_,d,w,_,read⟩ := h
  split at read
  next decl eq =>
    obtain ⟨pair,_⟩ := (reads_pure _).mp read
    exact (Prod.mk.inj pair).2 ▸ from_frame eq
  next => simp at read

theorem Nominal.span (h : Nominal k s v t) : Span s t := by
  cases h with
  | domain read => exact read.span
  | record read => exact read.span (fun f => f.span)
  | sum read => exact read.span (fun f => f.span)
  | resource read => exact read.span

theorem Body.span (h : Body parserBodies path role pub start s v t) (ok : Unframed v.2.1) : Span s t := by
  cases h with
  | nominal _ _ read => exact (Span.advance.trans .advance).trans read.span
  | projection _ read => exact read.span
  | callable _ _ read => exact Span.advance.trans read.span
  | implementation _ read => exact read.span
  | frame _ read => exact (frame_special read ok).elim

theorem Item.span (h : Item parserBodies path role s d t) (ok : Unframed d.value) : Span s t := by
  obtain ⟨vis,body⟩ := h
  exact vis.span.trans (body.span ok)

private def productions := ["domain-decl","record-decl","sum-decl","resource-decl","function","forwarding-decl"]
private def publicShape (name : String) := optional (literal "pub") ⋅ ref name

def itemShapes : Rules := ("declaration",ref "projection-group") ::
  productions.map (fun name => ("declaration",publicShape name))

def declShapes := itemShapes ++ (partShapes ++ (domainShapes ++ (dataShapes ++ (functionShapes ++ forwardingShapes))))

theorem decl_rules (ok : Supplies g declShapes) :
    Supplies g itemShapes ∧ Supplies g partShapes ∧ Supplies g domainShapes ∧
      Supplies g dataShapes ∧ Supplies g functionShapes ∧ Supplies g forwardingShapes := by
  simpa only [declShapes,Grammar.supplies_append] using ok

theorem decl_types (ok : Supplies g declShapes) : Supplies g typeShapes :=
  (signature_rules (Grammar.supplies_append.mp (decl_rules ok).2.2.2.2.1).1).2.2.1

private theorem visible (vis : Visibility base p s) (rule : Syntax g (ref name) s t)
    (ok : Supplies g declShapes) (h : name ∈ productions) : Syntax g (ref "declaration") base t :=
  (vis.syntax.seq rule).grant ((decl_rules ok).1 "declaration" (publicShape name)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨name,h,rfl⟩)))

private theorem Nominal.syntax (h : Nominal k (advance (advance s)) v t)
    (kw : (token s).text = k) (n : Named (advance s) (token (advance s)).text)
    (vis : Visibility base pub s) (ok : Supplies g declShapes) (plain : PlainNames s) :
    Syntax g (ref "declaration") base t := by
  have name := plain.advance _ n
  have types := decl_types ok
  obtain ⟨_,parts,dom,ds,_⟩ := decl_rules ok
  cases h with
  | domain read => exact visible vis (read.syntax dom kw name) ok (by simp [productions])
  | record read => exact visible vis (RecordDecl.syntax read ds types plain kw name) ok (by simp [productions])
  | sum read => exact visible vis (SumDecl.syntax read ds types plain kw name) ok (by simp [productions])
  | resource read => exact visible vis (read.syntax kw name parts plain) ok (by simp [productions])

theorem Body.syntax (h : Body parserBodies path .source pub start s out t) (ordinary : OrdinaryValue out.2.1)
    (vis : Visibility base pub s) (blocks : Blocks g s) (ok : Supplies g declShapes)
    (plain : PlainNames s) (mode : s.logicalFrame = false) : Syntax g (ref "declaration") base t := by
  cases h with
  | frame _ read => exact (frame_special read ordinary.unframed).elim
  | implementation pkg _ => cases pkg
  | nominal kw n read => exact read.syntax kw.1 n vis ok plain
  | projection priv read =>
    subst pub
    cases vis
    exact (read.syntax (decl_rules ok).2.1 (decl_types ok) plain).grant
      ((decl_rules ok).1 "declaration" _ (by simp [itemShapes]))
  | callable _ name read =>
    obtain ⟨_,_,_,_,functions,forwarding⟩ := decl_rules ok
    rcases read.syntax (by simp) (.token name) ordinary (blocks.at_ .advance) functions forwarding plain mode with form | form
    all_goals exact visible vis form ok (by simp [productions])

theorem Item.syntax (h : Item parserBodies path .source s d t) (ordinary : OrdinaryValue d.value)
    (blocks : Blocks g s) (ok : Supplies g declShapes) (plain : PlainNames s) (mode : s.logicalFrame = false) :
    Syntax g (ref "declaration") s t := by
  obtain ⟨vis,body⟩ := h
  exact body.syntax ordinary vis (blocks.at_ vis.span) ok (plain.span vis.span) (vis.span.logical.trans mode)

end ViveProofs.Parser.Declarations
