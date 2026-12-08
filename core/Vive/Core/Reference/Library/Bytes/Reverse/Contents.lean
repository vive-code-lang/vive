-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model

/-! The two ends have been reversed after each swap. The unvisited
    middle still contains the original bytes. -/
namespace Vive.Core.Reference.Library.Bytes.Reverse
open Interleaving (valid)

def mirror (v : ByteView) (i : Nat) := v.length - i - 1

def content (v : ByteView) (m : Memory) (i : Nat) := byte m v (mirror v i)

theorem twice (inside : i < v.length) : mirror v (mirror v i) = i := by unfold mirror; omega

def swap (v : ByteView) (m : Memory) (i : Nat) :=
  write (write m v i (byte m v (mirror v i))) v (mirror v i) (byte m v i)

private def expected (v : ByteView) (m : Memory) (i j : Nat) :=
  if j < i ∨ mirror v j < i then content v m j else byte m v j

abbrev Stage (v : ByteView) (m n : Memory) (i : Nat) := Edited v m n (expected v m i)

theorem Stage.start : Stage v m m 0 := (Edited.same v m).agrees (by simp [expected])

theorem Stage.finish (s : Stage v m n i) (done : v.length-i ≤ i) : Edited v m n (content v m) := by
  refine s.agrees (fun j hj => ?_)
  unfold expected
  rw [if_pos (show j < i ∨ mirror v j < i by unfold mirror; omega)]

private theorem elsewhere (before : i < v.length) (inside : j < v.length)
    (left : j ≠ i) (right : j ≠ mirror v i) : expected v m i j = expected v m (i+1) j := by
  have same : (j < i+1 ∨ mirror v j < i+1) ↔ (j < i ∨ mirror v j < i) := by
    unfold mirror at *
    omega
  simp only [expected,same]

theorem Stage.middle (s : Stage v m n i) (inside : i < v.length) (same : mirror v i = i) :
    Stage v m n (i+1) := by
  refine s.agrees (fun j hj => ?_)
  by_cases mid : j = i
  · subst j
    simp [expected,same,content]
  exact elsewhere inside hj mid (by rwa [same])

theorem Stage.swap (s : Stage v m n i) (backed : valid m v) (ext : v.external) (pair : i < mirror v i) :
    Stage v m (Reverse.swap v n i) (i+1) := by
  have left : i < v.length := by unfold mirror at pair; omega
  have right : mirror v i < v.length := by unfold mirror; omega
  have inside : ¬mirror v i < i := Nat.not_lt.mpr (by omega)
  apply ((s.write backed left _ ext).write backed right _ ext).agrees
  intro j hj
  by_cases low : j = i
  · subst j
    simp only [if_neg (Nat.ne_of_lt pair),if_pos rfl]
    rw [s.atIndex _ right]
    simp [expected,twice left,inside,content]
  by_cases high : j = mirror v i
  · subst j
    simp only [if_pos rfl]
    rw [s.atIndex _ left]
    simp [expected,twice left,inside,content]
  simp only [if_neg low,if_neg high]
  exact elsewhere left hj low high

/-- Reversing twice restores all selected bytes. Confinement also
    preserves every other byte and all non-byte memory state. -/
theorem involution (first : Edited v m n (content v m)) (second : Edited v n final (content v n)) :
    Edited v m final (byte m v) := by
  refine ⟨first.confined.trans second.confined,fun i hi => ?_⟩
  have room : mirror v i < v.length := by unfold mirror; omega
  rw [second.atIndex i hi,content,first.atIndex _ room,content,twice hi]

end Vive.Core.Reference.Library.Bytes.Reverse
