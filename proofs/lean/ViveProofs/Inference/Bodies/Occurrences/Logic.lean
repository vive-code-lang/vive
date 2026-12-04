-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Leaf

/-! Both operands of a logical operator read the same
    Boolean type. Its pending-task comparison preserves
    the occurrence records before the final site write. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

private theorem booleans {t : Token} (ok : logic t) :
    expressionCore (.binary t a b) i = (do
      let p ← fresh (some boolTy)
      let _ ← expression a (some p)
      let pending := (←get).pending
      let _ ← expression b (some p)
      samePending b.site pending
      Elaboration.note t.toSite p) := by
  have eq : expressionCore (.binary t a b) i = expression (.binary t a b) := by
    rw [expression_none,expressionCore.eq_def,expressionCore.eq_def]
  rw [eq,Predicates.method ok]
  simp only [Predicates.operands,Predicates.right,discard_then]

theorem logical (g : logic t) (l : Reader plan a) (r : Reader plan b) : Core plan (.binary t a b) := by
  intro q i v z ctx slot ok σ m
  rw [booleans g] at ok
  obtain ⟨p,_,alloc,h⟩ := (reads_bind ..).mp ok
  obtain ⟨x,_,one,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,get_,h⟩ := (reads_bind ..).mp h
  cases get_
  obtain ⟨y,_,two,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,pending,write⟩ := (reads_bind ..).mp h
  obtain ⟨⟨_,move⟩,bound,typed⟩ := fresh_type ctx.ready ctx.ready.boolean alloc
  have left := l.given (ctx.after (Conversions.erased move)) bound one
  have right := r.given (left.next (ctx.after (Conversions.erased move))) (left.bound bound) two
  have sat := rewind pending (rewind write m)
  have old := right.retain sat
  have ty := typed σ (left.retain old)
  obtain ⟨_,lhs,w⟩ := left.paints σ old
  obtain ⟨_,rhs,k⟩ := right.paints σ sat
  have table_ := table_eq move.same.signatures
  rw [left.expected old,table_] at lhs
  rw [right.expected sat,left.table,table_] at rhs
  obtain ⟨eq,root⟩ := note write σ
  subst v
  have end_ : binaryTail t (σ p) (σ p) = record t.toSite (σ p) := by simp [binaryTail,g]
  rw [←end_] at root
  exact ⟨_,.binary lhs rhs (fun _ => ty),(quiet alloc σ).enter ((w.then k).then ((quiet pending σ).enter root))⟩

end ViveProofs.Inference.Bodies.Occurrences
