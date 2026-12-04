-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Uses
import ViveProofs.Optimization.WordFacts.Feedback.Operands
import ViveProofs.Optimization.WordFacts.Feedback.Cache

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open ViveProofs.Optimization.WordFacts (Accurate wordFacts_sound)
open ViveProofs.Optimization.WordFacts.Physical (AtFrame ReadsAt here)
open SSA.WordFacts (comparison)
open SSA.WordFacts.Memo (Extends)

/-- The fixed point contains sufficient masks for the actual pair
of inputs at two visits to a binary instruction. -/
theorem Closed.binary (closed : Closed c d cache) (acc : Accurate c cache)
    (original : AtFrame c pc s) (alternate : AtFrame c pc t)
    (site : (here c pc).instruction = .step (.bin f dst u v) i j)
    (left : ReadsAt (here c pc) s u a) (right : ReadsAt (here c pc) s v b)
    (left' : ReadsAt (here c pc) t u x) (right' : ReadsAt (here c pc) t v y) :
    Sufficient f (mask d (.result pc home true)) a b x y (used d u,used d v) := by
  intro sameL sameR
  by_cases zero : mask d (.result pc home true) = 0
  · simp [zero]
  obtain ⟨p,q⟩ := closed.bin .self zero site
  exact WordFacts.Feedback.observed original alternate acc site left right left' right' (sameL.restrict p) (sameR.restrict q)

theorem Closed.selected (closed : Closed c d cache) (acc : Accurate c cache)
    (original : AtFrame c pc s) (site : (here c pc).instruction = .step (.select f dst u v l r) i j)
    (left : ReadsAt (here c pc) s u a) (right : ReadsAt (here c pc) s v b)
    (sameL : Agrees (used d u) a x) (sameR : Agrees (used d v) b y)
    (values : Agrees (used d (if f.eval a b then l else r)) (if f.eval a b then p else q) (if f.eval a b then z else w)) :
    Agrees (mask d (.result pc home true)) (if f.eval a b then p else q) (if f.eval x y then z else w) := by
  by_cases zero : mask d (.result pc home true) = 0
  · simp [zero]
  have holds : ∀ answer, choice c cache f u v = some answer → answer = f.eval a b := by
    have next := (wordFacts_sound c u _ acc).1
    intro answer implied
    have first := (original.word site (.tail _ (.tail _ (.tail _ (.head _)))) left acc).1
    have last := (original.word site (.tail _ (.tail _ (.head _))) right next).1
    exact (comparison first last implied).symm
  obtain ⟨first,last,src⟩ := closed.select Extends.self zero site holds
  rw [←complete.mp (sameL.restrict first),←complete.mp (sameR.restrict last)]
  exact values.restrict src

/-- The closure, seed and cache properties of the solver hold
simultaneously from the initial empty fact cache. -/
theorem sound (c : Context) (inputs : Vive.Core.BitDemand.Inputs) (exits : Vive.Core.BitDemand.Exits) :
    let out := Vive.Core.BitDemand.solve c inputs exits {}
    Solution c inputs exits out.1 out.2 ∧ Accurate c out.2 :=
  ⟨solved _ _ _ _,WordFacts.Feedback.solve _ _ _ _ .empty⟩

end ViveProofs.Optimization.BitDemand.Worklist
