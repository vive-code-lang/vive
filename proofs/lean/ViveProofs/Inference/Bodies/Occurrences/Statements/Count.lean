-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Endpoint
import ViveProofs.Inference.Bodies.Occurrences.Statements.Index

/-! The count's endpoint, its storage requirement
    and the introduced index all share one type.
    Its nested receipt follows the endpoint. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

private def prepareCount (q : Problem) (n : Token) (e : Expr) (v : Var) :=
  {q with constraints := q.constraints.push (q.path,.count n.toSite v),stored := q.stored.insert e.site.key}

private theorem move (ready : Ready q) (lt : v < q.store.size) : Blocks.Delta q (prepareCount q n e v) [(q.path,.count n.toSite v)] := by
  have r : Ready (prepareCount q n e v) := ready.after rfl (Nat.le_refl _) ready.valid ready.anchors
  exact ⟨r,rfl,Nat.le_refl _,by simp [prepareCount],by simpa [Scoped,prepareCount,Constraint.subject],fun _ h => h⟩

private theorem setup (q n e v σ) : Wrote q (prepareCount q n e v) σ (demand (σ v) ++ save e) :=
  ⟨by simp [tape,prepareCount,operands,demands,Inference.demand,Constraint.subject,demand,save],rfl⟩

theorem count (shape : Term plan.allowed e) (body : Block plan env xs) : One plan env (.count n e xs) := by
  intro q lead b z ctx same ok σ m
  rw [Blocks.count_method] at ok
  obtain ⟨v,u,head,last⟩ := (reads_bind ..).mp ok
  have ready := Conversions.Scripts.read_end ctx.context (Conversions.reads shape)
  unfold Parser.Reads at head
  rw [head] at ready
  obtain ⟨_,_,g⟩ := ready
  let k := prepareCount u n e v
  change Parser.Reads (Blocks.repeatIndex n xs v) k b z at last
  have d := move (n := n) (e := e) g.move.ready g.bound
  have old := g.block.move.then (Conversions.erased d)
  have r := index body (ctx.after old) (old.env.trans same) g.bound last
  obtain ⟨_,⟨p,inner,rfl⟩,w⟩ := r.writes σ m
  obtain ⟨t,v_,s⟩ := endpoint shape ctx.context head σ (r.retains m)
  have ty : k.result = q.result := old.same.result
  rw [table_eq old.signatures,ty] at inner
  refine ⟨_,.count v_ inner,?_⟩
  simpa only [countTail,assoc] using (s.then (setup u n e v σ)).then w

end ViveProofs.Inference.Bodies.Occurrences.Statements
