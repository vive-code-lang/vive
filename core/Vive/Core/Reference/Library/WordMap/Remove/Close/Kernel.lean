-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Close.Shift

/-! A full circuit bounds all possible scans. The loop stops at a
    vacancy, targeting the exact repaired backing in the model. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

namespace Close
open Machine
variable {K : Type} [KeyForm K] {k : K} {t : Table K} {x : Pair K} {read : Pair K → Value}

def result (read : Pair K → Value) (e : End K) := args read e.table e.hole

private theorem walk [DecidableEq K] (c : Certificate p q K) (v : Chain t b hole pos) (enough : Enough t b pos n) :
    Returns p policy (20*n) ⟨q,1,slots read t hole pos tmp⟩ m true (result read (sweep n t hole pos)) m := by
  induction n generalizing t hole pos tmp with
  | zero => have := v.progress enough; omega
  | succ n ih =>
    cases hit : t.at? (following t pos)
    · rw [sweep,hit]
      exact (vacant c v hit).extend (by omega)
    rename_i x
    have bound := v.advance hit enough
    apply resident (fuel := 20*n) c v hit
    · intro move temp
      rw [sweep,hit]
      simp only [move,↓reduceIte]
      exact ih (v.shift hit move) (by simpa [Enough] using bound)
    · intro skip temp
      rw [sweep,hit]
      simp only [skip,↓reduceIte]
      exact ih (v.keep hit skip) bound

theorem Certificate.repairs [DecidableEq K] (c : Certificate p q K) (v : Chain t b hole hole) :
    Returns p policy (20*t.width+1) (frame q (args read t hole)) m true (result read (repair t hole)) m := by
  have done := walk (read := read) (policy := policy) (m := m) (tmp := {}) c v (n := t.width) (Nat.le_add_right ..)
  rw [frame,entry_vacant_locals c.body.vacant]
  exact done.before (step (ok := true) (c.body.site 0) rfl)

end Close

end Remove

end Vive.Core.Reference.Library.WordMap
