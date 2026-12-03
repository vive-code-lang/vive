-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Intervals

namespace ViveProofs.Scheduling.Lexical.Host.Guards

namespace Formula

private def testAt (c : Cut) (side : Bool) (b : Cut) :=
  if c.slot = b.slot ∧ side ∧ c.limit ≤ b.limit then .yes
  else if c.slot = b.slot ∧ ¬side ∧ b.limit ≤ c.limit then .no
  else test b

private theorem test_at {c : Cut} (chosen : side = decide (c.holds ws)) :
    (testAt c side b).holds ws ↔ b.holds ws := by
  unfold testAt
  split
  · rename_i h; obtain ⟨eq,ok,bound⟩ := h
    simp [chosen,Cut.holds,eq] at ok
    simp [holds,Cut.holds]; omega
  · split
    · rename_i h; obtain ⟨eq,ok,bound⟩ := h
      simp [chosen,Cut.holds,eq] at ok
      simp [holds,Cut.holds]; omega
    · rfl

private def reduce (test : Cut) (side : Bool) : Formula → Formula
  | .test b => testAt test side b
  | .not p => (reduce test side p).neg
  | .and p q => (reduce test side p).both (reduce test side q)
  | .or p q => (reduce test side p).either (reduce test side q)
  | p => p

private theorem reduce_holds {cut : Cut} (p : Formula) (chosen : side = decide (cut.holds ws)) :
    (reduce cut side p).holds ws ↔ p.holds ws := by
  have test (b : Cut) : (testAt cut side b).holds ws ↔ b.holds ws := test_at chosen
  clear chosen
  induction p <;> simp [reduce,holds, *]

private def cuts : Formula → List Cut
  | .test c => [c]
  | .not p => cuts p
  | .and p q | .or p q => cuts p ++ cuts q
  | _ => []

/-- Compare the interval formulas on every side of their bounds.
    An identical residual formula needs no further case split. -/
private def check : List Cut → Formula → Formula → Bool
  | [],p,q => decide (p=q)
  | c::cs,p,q =>
    if p=q then true else
      check cs (reduce c true p) (reduce c true q) && check cs (reduce c false p) (reduce c false q)

private theorem sound (ok : check cs a b) : a.holds ws ↔ b.holds ws := by
  induction cs generalizing a b with
  | nil => rw [of_decide_eq_true ok]
  | cons c cs ih =>
    by_cases same : a=b
    · rw [same]
    simp only [check,same,↓reduceIte,Bool.and_eq_true] at ok
    cases side : decide (c.holds ws)
    · exact (reduce_holds a side.symm).symm.trans ((ih ok.2).trans (reduce_holds b side.symm))
    · exact (reduce_holds a side.symm).symm.trans ((ih ok.1).trans (reduce_holds b side.symm))

def agree (a b : Formula) := check (a.cuts ++ b.cuts).eraseDups a b

theorem agree_iff (valid : agree a b) (ws : Words) : a.holds ws ↔ b.holds ws := sound valid

end Formula

end ViveProofs.Scheduling.Lexical.Host.Guards
