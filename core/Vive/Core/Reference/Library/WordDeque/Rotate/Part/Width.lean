-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Transfer

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
variable {α : Type} [Resident α] {v : Ring α} {n k i : Nat}

def span (q : Operation) (cap pos : Nat) :=
  match q with | .left => cap-pos | .right => pos+1
def sending (q : Operation) (v : Ring α) := span q v.cap (fromPos q v)
def receiving (q : Operation) (v : Ring α) := span q v.cap (toPos q v)
def width (q : Operation) (v : Ring α) (k : Nat) := min k (min (sending q v) (receiving q v))

theorem width_le (q : Operation) (v : Ring α) (k) :
    width q v k ≤ k ∧ width q v k ≤ sending q v ∧ width q v k ≤ receiving q v := by
  unfold width; omega

private theorem backward (h : v.Valid) (pos : 0 < n) (fit : n ≤ i+1)
    (idx : i < v.cap) (line : n ≤ v.pos i+1) :
    v.pos (i+1-n) = v.pos i+1-n := by
  have small := h.inside (by omega)
  unfold Ring.pos Cycle.after at line ⊢
  split <;> split <;> split at line <;> omega

theorem right (h : v.Valid) (pos : 0 < n) (fit : n ≤ v.len) (spare : v.len < v.cap)
    (a : n ≤ sending .right v) (b : n ≤ receiving .right v) :
    src .right v n = fromPos .right v+1-n ∧ dst .right v n = toPos .right v+1-n := by
  have lo := backward (i:=v.len-1) h pos (by omega) (by omega) a
  have hi := backward (i:=v.cap-1) h pos (by omega) (by omega) b
  rw [show v.len-1+1=v.len by omega] at lo
  rw [show v.cap-1+1=v.cap by omega] at hi
  exact ⟨lo,hi⟩

theorem straight (q : Operation) (h : v.Valid) (pos : 0 < k) (fit : k ≤ v.len) (spare : v.len < v.cap) :
    Straight q v (width q v k) := by
  have lo : fromPos q v < v.cap := h.position (Nat.lt_trans (origin q (by omega)) spare)
  have hi : toPos q v < v.cap := h.position (space q spare).2
  obtain ⟨sm,a,b⟩ := width_le q v k
  have positive : 0 < width q v k := by
    unfold width sending receiving span
    cases q <;> dsimp <;> omega
  have fits : width q v k ≤ v.len := by omega
  cases q
  · change width .left v k ≤ v.cap-src .left v (width .left v k) at a
    change width .left v k ≤ v.cap-dst .left v (width .left v k) at b
    exact ⟨positive,fits,spare,by omega,by omega⟩
  · obtain ⟨l,r⟩ := right h positive fits spare a b
    change width .right v k ≤ fromPos .right v+1 at a
    change width .right v k ≤ toPos .right v+1 at b
    exact ⟨positive,fits,spare,by omega,by omega⟩

theorem left_width (h : v.Valid) (k) :
    width .left v k = min k (v.cap-max v.head (toPos .left v)) := by
  dsimp [width,sending,receiving,span]
  rw [start h];omega

theorem right_width (v : Ring α) (k) :
    width .right v k = min k (min (fromPos .right v) (toPos .right v)+1) := by
  dsimp [width,sending,receiving,span]
  omega

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
