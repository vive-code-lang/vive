-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Query
import Vive.Core.SSA.WordFacts.Transfer

/-! A word fact refined along a comparison applies to the dynamic
    word read by that comparison. Joins refine each incoming value
    before combining their bounds. -/
namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

def Satisfies (test : Option Predicate) (x : UInt64) :=
  ∀ rel n, test = some (rel,n) → rel.holds x.toNat n.toNat

theorem constrain (h : Matches f x) (guarded : Satisfies pred x) : Matches (f.when pred) x := by
  cases pred with
  | none => exact h
  | some test => exact refine_ h test.1 (guarded _ _ rfl)

theorem onEdge_sound (h : Matches f x) (guarded : Satisfies (edgePredicate p e v) x) :
    Matches (onEdge p e v f) x := constrain h guarded

theorem atSite_sound (h : Matches f x) (guarded : Satisfies (sitePredicate c pc v) x) :
    Matches (atSite c pc v f) x := constrain h guarded

def Guarded (c : Context) (e : Edge) (v : SSA.Value) (x : UInt64) := match e with
  | .entry => True
  | .from pc _ => Satisfies (sitePredicate c pc v) x ∧ Satisfies (edgePredicate c.p e v) x

theorem guarded (h : Matches f x) (g : Guarded c edge src x) : Matches (Memo.edgeFact c edge src f) x := by
  cases edge with
  | entry => exact h
  | «from» _ _ => exact onEdge_sound (atSite_sound h g.1) g.2

/-- The operand of the comparison uses the same dynamic word, when
it names the queried definition. Literals are read at their face value. -/
def Observes (key : SSA.Value) (x : UInt64) : Word → UInt64 → Prop
  | .literal n, y => n = y
  | .use src, y => src = key → x = y
  | .load _, _ => True

theorem predicate_sound (rel : IR.WordRelation) (holds : rel.holds a.toNat b.toNat)
    (lhs : Observes key x l a) (rhs : Observes key x r b) : Satisfies (predicate rel key l r) x := by
  intro test n eq
  unfold predicate at eq
  split at eq
  · split at eq
    · rename_i same
      cases eq
      rw [lhs (beq_iff_eq.mp same),rhs]
      exact holds
    · contradiction
  · split at eq
    · rename_i same
      cases eq
      rw [rhs (beq_iff_eq.mp same),lhs]
      exact IR.WordRelation.flip_sound holds
    · contradiction
  · contradiction

theorem edge_taken (site : p.graph.sites[pc]!.instruction = .step (.cmp cmp l r) y n)
    (taken : (exit == .success) = cmp.eval a b)
    (lhs : Observes key x l a) (rhs : Observes key x r b) :
    Satisfies (edgePredicate p (.from pc exit) key) x := by
  simp only [edgePredicate,site,taken]
  exact predicate_sound _ (IR.Cmp.edge_sound ..) lhs rhs

end ViveProofs.Optimization.WordFacts
