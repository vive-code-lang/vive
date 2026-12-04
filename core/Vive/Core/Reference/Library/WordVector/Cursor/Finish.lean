-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Compaction.Finish

/-! Specialize the finish loop to the logical word-vector contract. -/
namespace Vive.Core.Reference.Library.WordVector.Cursor.Finish
open Machine
variable {v : Buffer}

abbrev Certificate := Library.Compaction.Finish.Certificate
def certify? [DecidableEq Instr] (proc : CheckedProc) := Library.Compaction.Finish.certify? proc

def args (v : Buffer) (h xs) := #[some (live v h xs),none]
def output (v : Buffer) := #[none,some v.owner]

theorem Certificate.finish (c : Certificate q) (v : Buffer) (h : Nat) (xs : List UInt64) :
    Returns p policy (2*xs.length+4) (frame q (args v h xs)) m true (output (v.extend xs)) m := by
  have budget := Library.Compaction.Finish.Certificate.exact (m := m) (p := p) (policy := policy)
    (cap := v.cap) c (state v h xs) (2*xs.length+4)
  have bound : Core.Compaction.Finish.cost (state v h xs) ≤ 2*xs.length+4 := by
    unfold Core.Compaction.Finish.cost
    split
    · omega
    · simp [state]
  rw [if_pos bound,finished] at budget
  exact ⟨_,budget,rfl⟩

end Vive.Core.Reference.Library.WordVector.Cursor.Finish
