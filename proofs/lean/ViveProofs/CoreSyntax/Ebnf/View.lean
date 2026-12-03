-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ViewRules
import ViveProofs.CoreSyntax.View.Resolve
import ViveProofs.Grammar.Search

/-! Both directions between the displayed view-program production
    and the parser used by Core. The names and extents in the tree
    are interpreted by the production parser. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Frontend.ViewSyntax (readView)
open Vive.Core

theorem Views.derive (linked : Views g) (form : View.Form ws p) : Tree g ws := by
  induction form <;> apply (node_iff linked).mpr
  case skip => exact .inl rfl
  case load h => exact .inr (.inl ⟨_,_,rfl,h⟩)
  case store i value => exact .inr (.inr (.inl ⟨_,_,_,_,rfl,i,value⟩))
  case seq left right l r =>
    exact .inr (.inr (.inr (.inl ⟨_,rfl,_,_,rfl,l,r⟩)))
  case fork first left second right l r =>
    have a : LoanTree g _ := ⟨_,_,_,rfl,first,l⟩
    have b : LoanTree g _ := ⟨_,_,_,rfl,second,r⟩
    refine .inr (.inr (.inr (.inr ⟨_,rfl,_,_,?_,a,b⟩)))
    simp [List.append_assoc]

theorem Views.form (linked : Views g) (parsed : Tree g ws) : ∃ tree, View.Form ws tree := by
  rcases (node_iff linked).mp parsed with rfl | load | store | seq | fork
  · exact ⟨_,.skip⟩
  · obtain ⟨_,_,rfl,i⟩ := load
    exact ⟨_,.load i⟩
  · obtain ⟨_,_,_,_,rfl,i,value⟩ := store
    exact ⟨_,.store i value⟩
  · obtain ⟨_,head,xs,ys,pair,l,r⟩ := seq
    have smaller : xs.length < ws.length ∧ ys.length < ws.length := by rw [head,pair]; simp; omega
    obtain ⟨_,a⟩ := linked.form l
    obtain ⟨_,b⟩ := linked.form r
    rw [head,pair]
    exact ⟨_,.seq a b⟩
  · obtain ⟨_,head,_,_,pair,⟨_,first,xs,xword,x,l⟩,⟨_,second,ys,yword,y,r⟩⟩ := fork
    have smaller : xs.length < ws.length ∧ ys.length < ws.length := by rw [head,pair,xword,yword]; simp; omega
    obtain ⟨left,a⟩ := linked.form l
    obtain ⟨right,b⟩ := linked.form r
    rw [head,pair,xword,yword]
    refine ⟨.fork first left second right,?_⟩
    simpa [List.append_assoc] using View.Form.fork x a y b
termination_by ws.length
decreasing_by all_goals omega

theorem view_iff (linked : Views g) : Tree g ws ↔ ∃ tree, readView ws.length ws = .ok (tree,[]) := by
  simp only [View.complete_iff]
  exact ⟨linked.form,fun ⟨_,h⟩ => linked.derive h⟩

theorem search_views (linked : Views g) :
    (Grammar.search g vocabulary (.ref "view-program") ws).isSome ↔ ∃ tree, readView ws.length ws = .ok (tree,[]) := by
  rw [Grammar.search_iff]
  exact view_iff linked

/-- The public decoder accepts a views opcode exactly when the owner
    resolves in the frame and its entire body derives from the EBNF. -/
theorem views_opcode (linked : Views g) : (∃ op, Check.resolveOp p scope ("views" :: name :: args) = .ok op) ↔
    (∃ i, Index (scope.decl.slots.map (·.name)) name i) ∧ Tree g args := by
  simp only [resolve_views_iff,view_iff linked,View.complete_iff]
  constructor
  · rintro ⟨_,_,_,owner,tree,_⟩; exact ⟨⟨_,owner⟩,_,tree⟩
  · rintro ⟨⟨_,owner⟩,_,tree⟩; exact ⟨_,_,_,owner,tree,rfl⟩

end ViveProofs.CoreSyntax.Ebnf
