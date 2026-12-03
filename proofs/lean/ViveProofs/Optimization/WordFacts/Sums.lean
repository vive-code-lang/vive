-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Producer

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

/-- The addition was formed from this dynamic operand. In a loop an
identical numeric name from a different visit is insufficient evidence. -/
def Sum (values : Values) (l r : Word) (part total : UInt64) :=
  ∃ a b, Reads values l a ∧ Reads values r b ∧ (part = a ∨ part = b) ∧ total = a+b

def Tracks (c : Context) (a b : Word) (x y : UInt64) :=
  ∀ pc dst u v d i j, b = .use (.result pc dst true) →
    c.p.graph.sites[pc]!.instruction = .step (.bin .add d u v) i j →
    (sameValue a u || sameValue a v) → Sum (Origin c) u v x y

private theorem additive {p : CheckedProc} (site : noWrap? p cmp a b = some fit) (yes : fit.op = .add) :
    cmp = .le ∧ ∃ pc dst d i j, b = .use (.result pc dst true) ∧
      p.graph.sites[pc]!.instruction = .step (.bin .add d fit.left fit.right) i j ∧
      (sameValue a fit.left || sameValue a fit.right) := by
  unfold noWrap? at site
  dsimp only at site
  split at site <;> try contradiction
  all_goals
    dsimp only [bind,Option.bind] at site
    split at site <;> try contradiction
    split at site <;> try contradiction
    all_goals simp [guard,pure,Pure.pure] at site
  all_goals first | cases site; cases yes | skip
  rename_i pc slot ins d x y i j law
  by_cases pair : sameValue a x = true ∨ sameValue a y = true <;> simp [pair] at site
  cases site
  exact ⟨rfl,pc,slot,d,i,j,rfl,law,Bool.or_eq_true_iff.mpr pair⟩

private theorem ordered (lh : Matches f m) (rh : Matches g n) (ok : f.high ≤ largest-g.high)
    (side : x = m ∨ x = n) : IR.Cmp.le.eval x (m+n) := by
  have fits := no_carry ok
  have a := lh.upper
  have b := rh.upper
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_add] at *
  rcases side with rfl | rfl <;> omega

theorem noWrap_sound (from_ : Tracks c a b x y) (site : noWrap? c.p cmp a b = some fit) (yes : fit.op = .add)
    (lf : Covers (Reads (Origin c) fit.left) f) (rf : Covers (Reads (Origin c) fit.right) g) (ok : fit.admits f g) :
    cmp.eval x y := by
  obtain ⟨rfl,pc,dst,d,i,j,right,op,pair⟩ := additive site yes
  obtain ⟨l,r,lv,rv,side,rfl⟩ := from_ pc dst _ _ d i j right op pair
  simp only [Fits.admits,yes,decide_eq_true_eq] at ok
  exact ordered (lf _ lv) (rf _ rv) ok side

end ViveProofs.Optimization.WordFacts
