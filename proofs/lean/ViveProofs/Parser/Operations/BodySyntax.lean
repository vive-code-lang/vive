-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.ActionSyntax

/-! Transfer the complete operation body, including both nesting
modes, to its S0 production. The terminal action occupies the final
segment of a simple body. -/
namespace ViveProofs.Parser.Operations
open Grammar (Rules Supplies)
open Grammar.Rule (ref many)
open Declarations (Advancing)
open Vive.Surface (Cursor)
open Vive.Surface.Operations.Reader (terminal)

private theorem actions_syntax (h : Actions child false s acts t) (valid : ValidBody acts)
    (rules : Supplies g operationShapes) (move : Advancing child) (children : Children g false child)
    (plain : PlainNames s) :
    ∃ u, Syntax g (many (ref "operation-action")) s u ∧ Syntax g Shapes.final_ u t := by
  induction h with
  | stop _ => cases valid
  | next _ first rest ih =>
    cases valid with
    | last end_ ok =>
      cases rest
      have head := first.1.ordinary ok plain rules move children
      exact ⟨_,.none,by simpa [actionShape,end_] using head⟩
    | before early ok others =>
      have head := first.1.ordinary ok plain rules move children
      simp [actionShape,early] at head
      obtain ⟨u,more,last⟩ := ih others (plain.span (first.1.span move))
      exact ⟨u,head.more more,last⟩

private theorem lexical_syntax (h : Actions child true s acts t) (valid : ValidBody acts)
    (rules : Supplies g operationShapes) (move : Advancing child) (children : Children g true child)
    (plain : PlainNames s) : LexicalStep g s t := by
  cases h with
  | stop _ => cases valid
  | next _ first rest =>
    cases rest with
    | next go => exact (go (first.2 rfl)).elim
    | stop =>
      cases valid with
      | last _ ok => exact first.1.lexical ok plain rules move children
      | before _ _ later => cases later

theorem Layer.syntax (h : Layer child lex nested s acts t) (valid : ValidBody acts.toList)
    (rules : Supplies g operationShapes) (move : Advancing child) (children : Children g lex child)
    (plain : PlainNames s) : Syntax g (ref (bodyName lex)) s t := by
  obtain ⟨op,actions,_,_⟩ := h
  have end_ := actions.end_
  simp at end_
  have choices := (shape_parts rules).2.1
  cases lex
  · obtain ⟨_,head,tail⟩ := actions_syntax actions valid rules move children plain.advance
    exact ((Syntax.literal op).seq ((head.seq tail).seq (Syntax.literal end_))).grant
      (choices "operation-body" (Shapes.braced Shapes.steps) (by simp [Shapes.acts]))
  · obtain ⟨r,mem,body⟩ := lexical_syntax actions valid rules move children plain.advance
    exact ((Syntax.literal op).seq (body.seq (Syntax.literal end_))).grant
      (choices "lexical-body" (Shapes.braced r) (List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩)))

theorem Body.syntax (h : Body lex nested s acts t) (valid : ValidBody acts.toList)
    (rules : Supplies g operationShapes) (plain : PlainNames s) : Syntax g (ref (bodyName lex)) s t := by
  induction h with
  | node child sub layer ih =>
    exact layer.syntax valid rules (fun b => (sub _ _ _ b).span) (fun b => ih _ _ _ b) plain

theorem Alternatives.lexical (h : Alternatives true s pair t) (success : ValidArm pair.1)
    (refusal : ValidArm pair.2) (rules : Supplies g operationShapes) (plain : PlainNames s) :
    Syntax g (Shapes.branches "lexical-body") s t := by
  cases h with
  | success raw | refusal raw => cases raw
  | both yes alt no =>
    exact (yes.syntax (success _ rfl) rules plain).seq
      ((Syntax.literal alt).seq (no.syntax (refusal _ rfl) rules (plain.span yes.span).advance))

theorem Alternatives.ordinary (h : Alternatives false s pair t) (success : ValidArm pair.1)
    (refusal : ValidArm pair.2) (rules : Supplies g operationShapes) (plain : PlainNames s) :
    ∃ r ∈ Shapes.variants, Syntax g r s t := by
  cases h with
  | success _ yes _ => exact ⟨ref "operation-body",by simp [Shapes.variants],yes.syntax (success _ rfl) rules plain⟩
  | refusal _ kw no =>
    exact ⟨Shapes.refusal,by simp [Shapes.variants],(Syntax.literal kw).seq (no.syntax (refusal _ rfl) rules plain.advance)⟩
  | both yes alt no =>
    exact ⟨Shapes.branches "operation-body",by simp [Shapes.variants],(yes.syntax (success _ rfl) rules plain).seq
      ((Syntax.literal alt).seq (no.syntax (refusal _ rfl) rules (plain.span yes.span).advance))⟩

theorem Declaration.syntax (h : Declaration s op t) (valid : ValidDeclaration op)
    (rules : Supplies g operationShapes) (plain : PlainNames s) :
    Syntax g (ref "declaration") s t := by
  obtain ⟨vis,n,xs,eq,target,values,branches,_⟩ := h
  obtain ⟨args,_,decls⟩ := shape_parts rules
  have here := plain.span vis.span
  have name := n.syntax (g := g) here
  have before := here.span n.span
  have head := (before.span xs.span).advance
  have root := provider (g := g) target head valid.provider
  have middle := head.span target.span.1
  have lits := values.syntax args middle
  have after := middle.span values.span
  cases xs with
  | absent =>
    obtain ⟨r,mem,tail⟩ := branches.ordinary valid.success valid.refusal rules after
    have body := (name.seq ((Syntax.literal eq).seq (root.seq (lits.seq tail)))).grant
      (decls "operation-body-decl" (Shapes.ordinary r) (List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩)))
    exact (vis.syntax.seq body).grant
      (decls "declaration" (Shapes.public_ "operation-body-decl") (by simp [Shapes.declarations]))
  | given _ extra =>
    have entry := extra.syntax args before
    have tail := branches.lexical valid.success valid.refusal rules after
    have body := (name.seq (entry.seq ((Syntax.literal eq).seq (root.seq (lits.seq tail))))).grant
      (decls "lexical-operation-decl" Shapes.lexical (by simp [Shapes.declarations]))
    exact (vis.syntax.seq body).grant
      (decls "declaration" (Shapes.public_ "lexical-operation-decl") (by simp [Shapes.declarations]))

end ViveProofs.Parser.Operations
