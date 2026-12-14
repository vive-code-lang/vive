-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Width

/-! Moving the shorter side crosses each physical end at most once. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
variable {α : Type} [Resident α] {v : Ring α} {n k i : Nat} (q : Operation)

theorem compose (h : v.Valid) (fit : k+n ≤ v.len) :
    turn q (turn q v k) n = turn q v (k+n) := by
  induction k generalizing v with
  | zero => rw [zero q h,Nat.zero_add]
  | succ k ih =>
    have hv : (one q v).Valid := valid q h (by omega)
    have remain : k+n ≤ (one q v).len := by rw [size]; omega
    rw [←steps q h (by omega : k < v.len),ih hv remain,steps q h (by omega : k+n < v.len),
      show k+n+1=k+1+n by omega]

private theorem position (h : v.Valid) (fit : n ≤ v.cap) (inside : i < v.cap) :
    (turn q v n).pos i = Cycle.after v.cap (v.pos i) (q.cut v.cap n) := by
  have first := h.inside (by omega)
  have bound : q.cut v.cap n ≤ v.cap := by cases q <;> dsimp [Operation.cut] <;> omega
  change Cycle.after v.cap (v.pos (q.cut v.cap n)) i = _
  unfold Ring.pos Cycle.after
  split <;> split <;> split <;> split <;> omega

private def after (cap pos n : Nat) := if pos = n then cap else pos - n
private theorem advanceSpan (h : v.Valid) (fit : n ≤ v.cap) (inside : i < v.cap)
    (noWrap : n ≤ span q v.cap (v.pos i)) :
    span q v.cap ((turn q v n).pos i) = after v.cap (span q v.cap (v.pos i)) n := by
  have low := h.position inside
  rw [position q h fit inside]
  cases q <;> simp only [span,Operation.cut,Cycle.after,after] at noWrap ⊢ <;>
    split <;> split <;> omega

private theorem advance (h : v.Valid) (pos : 0 < k) (fit : k ≤ v.len) (spare : v.len < v.cap) :
    let n := width q v k
    sending q (turn q v n) = after v.cap (sending q v) n ∧
    receiving q (turn q v n) = after v.cap (receiving q v) n := by
  let n := width q v k
  obtain ⟨sm,a,b⟩ := width_le q v k
  have bound : n ≤ v.cap := by omega
  have l : Rotate.src (turn q v n) q = Rotate.src v q := by cases q <;> simp [Rotate.src]
  have r : Rotate.dst (turn q v n) q = Rotate.dst v q := by cases q <;> simp [Rotate.dst]
  constructor
  · change span q v.cap ((turn q v n).pos (Rotate.src (turn q v n) q)) = _
    rw [l]; exact advanceSpan q h bound (Nat.lt_trans (origin q (by omega)) spare) a
  · change span q v.cap ((turn q v n).pos (Rotate.dst (turn q v n) q)) = _
    rw [r]; exact advanceSpan q h bound (space q spare).2 b

private def crossing (pos k : Nat) := if pos < k then 1 else 0
def pieces (v : Ring α) (k : Nat) :=
  if k=0 then 0 else 1 + crossing (sending q v) k + crossing (receiving q v) k

theorem bounded : pieces q v k ≤ 3 := by
  unfold pieces crossing
  split
  · decide
  · split <;> split <;> decide

private theorem shrink (lim : k ≤ c) (h : n ≤ a) :
    crossing (after c a n) (k-n) ≤ crossing a k := by
  unfold crossing after; split <;> split <;> split <;> omega

theorem smaller (h : v.Valid) (pos : 0 < k) (fit : k ≤ v.len) (spare : v.len < v.cap) :
    let n := width q v k
    pieces q (turn q v n) (k-n) < pieces q v k := by
  let n := width q v k
  obtain ⟨l,r⟩ := advance q h pos fit spare
  obtain ⟨sm,a,b⟩ := width_le q v k
  have lim : k ≤ v.cap := by omega
  change pieces q (turn q v n) (k-n) < _
  unfold pieces; rw [l,r,if_neg (by omega : k≠0)]
  by_cases exhausted : k-n=0
  · rw [if_pos exhausted]; omega
  · rw [if_neg exhausted]
    have lt : n < k := by omega
    have edge : n = sending q v ∨ n = receiving q v := by unfold n width at lt ⊢; omega
    have drop : crossing (after v.cap n n) (k-n) < crossing n k := by
      simp only [after,if_true,crossing,if_pos lt, if_neg (by omega : ¬v.cap < k-n)];decide
    have low := shrink lim a
    have high := shrink lim b
    rcases edge with e | e <;> rw [←e] <;> dsimp only [n] at drop ⊢ <;> omega

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
