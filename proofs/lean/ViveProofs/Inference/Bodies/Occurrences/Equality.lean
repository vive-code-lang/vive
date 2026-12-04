-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Dual

/-! An equality test on ordinary operands uses their
    common type for the scalar demand and records the
    result at the comparison site. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

private theorem pair_tail {q : Problem} (ctx : Ready q) (run : Parser.Reads (Predicates.test s i) q v z) (σ) :
    Wrote q z σ (demand (σ i) ++ record s (σ v)) := by
  unfold Predicates.test at run
  obtain ⟨need,_,hit,run⟩ := (reads_bind ..).mp run
  have ne : need ≠ some .text := by
    obtain ⟨ty,u,val,_,_,ordinary⟩ := typeOf_stable ctx i
    cases (EStateM.Result.ok.inj (val.symm.trans hit)).1
    intro eq; obtain ⟨_,bad⟩ := (ordinary _ eq).1; cases bad
  simp only [bne_iff_ne,if_pos ne] at run
  obtain ⟨_,_,req,run⟩ := (reads_bind ..).mp run
  obtain ⟨_,_,add,end_⟩ := (reads_bind ..).mp run
  obtain ⟨rfl,label_⟩ := note end_ σ
  exact (quiet hit σ).enter ((require req σ).then ((quiet add σ).enter label_))

@[local infer_steps] theorem test_keeps (s i) : Persistence.Preserving (Predicates.test s i) := by
  unfold Predicates.test
  retains_types

private theorem op_pair (eq : Predicates.equality t.text) : SelectedPair t (Predicates.pair t) := by
  have plain : logic t = false := (Predicates.equal_plain eq).1
  have wrap : wrapping t = false := by
    simp only [Predicates.equality,Bool.or_eq_true,beq_iff_eq] at eq
    rcases eq with eq|eq <;> simp [wrapping,eq]
  intro q x y v z ctx a b ok σ m
  obtain ⟨⟨⟩,_,join,run⟩ := (reads_bind ..).mp ok
  have fit := rewind run m
  obtain ⟨ready,e⟩ := joining ctx a b join fit
  refine ⟨rewind join fit,e,?_⟩
  simpa [binaryTail,plain,wrap] using (quiet join σ).enter (pair_tail ready run σ)

theorem equality (test : Predicates.equality t.text) (l : Reader plan a) (r : Reader plan b) :
    Core plan (.binary t a b) := by
  intro q i v z ctx slot ok
  rw [unseeded] at ok
  obtain ⟨m,expr,change,⟨_,x,y⟩,_⟩ := Predicates.compared (a := a) (b := b) test ctx.ready
  unfold Parser.Reads at ok
  rw [expr] at ok
  have p := paired (op_pair test) (Predicates.equal_plain test).1 l r (ctx.after (Conversions.erased change)) ok
  intro σ model
  obtain ⟨_,val,out⟩ := p σ model
  rw [table_eq change.same.signatures] at val
  exact ⟨_,val,((quiet x σ).enter (quiet y σ)).enter out⟩

end ViveProofs.Inference.Bodies.Occurrences
