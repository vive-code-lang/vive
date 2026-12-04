-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Next

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

/-- Cut after n calls, saturated at the end in this direction. -/
def shifted (v : Arena) (r : UInt64) (k j : Nat) := if r = 0 then min v.n (k+j) else k-j

def rankAt (v : Arena) (r : UInt64) (k j : Nat) :=
  if r = 0 then (if k+j < v.n then some (k+j) else none)
  else if j < k then some (k-(j+1)) else none

theorem shifted_visit : visit v r (shifted v r k j) = rankAt v r k j := by
  unfold visit shifted rankAt
  by_cases forward : r = 0 <;> simp [forward] <;> split <;> split <;> simp_all <;> omega

theorem shifted_next : after v r (shifted v r k j) = shifted v r k (j+1) := by
  rw [after,shifted_visit]
  unfold shifted rankAt
  by_cases forward : r = 0 <;> simp [forward] <;> split <;> simp_all [past] <;> omega

theorem unique (first_ : rankAt v r k a = some i) (second : rankAt v r k b = some i) : a = b := by
  unfold rankAt at *
  by_cases f : r = 0 <;> simp [f] at * <;> omega

/-- A history records a real selected callable execution for each
    requested step, including all calls beyond exhaustion. -/
inductive History (v : Arena) (r : UInt64) (k : Nat) (p : Checked) (pol : RunPolicy) (q : CheckedProc)
    (mem : Memory) (start : Tape) : Nat → Tape → Prop where
  | nil : History v r k p pol q mem start 0 start
  | step (prior : History v r k p pol q mem start j t)
      (ran : Returns p pol cost (Machine.frame q (args v r (shifted v r k j) t none)) mem
        (rankAt v r k j).isSome (args v r (shifted v r k (j+1)) out (binding v.toStore (rankAt v r k j))) mem)
      (exhausted : rankAt v r k j = none → out = t) : History v r k p pol q mem start (j+1) out

theorem history (g : Next.Layout p q) (v : Arena) (r : UInt64) (k : Nat) (t : Tape)
    (valid : Prepared v r t k) (n : Nat) :
    ∃ out, History v r k p pol q mem t n out ∧ Prepared v r out (shifted v r k n) ∧ t.path.Same out.path := by
  induction n with
  | zero =>
    refine ⟨t,.nil,?_,.refl _⟩
    simpa [shifted,Nat.min_eq_right valid.bound] using valid
  | succ n ih =>
    obtain ⟨u,h,ok,same⟩ := ih
    obtain ⟨cost,out,ran,next,kept,identical⟩ := Next.worker (pol:=pol) (m:=mem) g v r _ u ok
    simp only [output,shifted_next,shifted_visit] at ran next identical
    exact ⟨out,.step h ran identical,next,same.trans kept⟩

end Cursor

end ViveProofs.Libraries.BTree
