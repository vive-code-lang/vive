-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Cursor
import Vive.Core.Reference.Library.WordMap.Remove.Repair

/-! Backshift can reorder unvisited buckets. It exchanges a vacancy
    and a resident within the unread suffix and preserves the cut. -/
namespace Vive.Core.Reference.Library.WordMap.Filter
variable {K : Type} {t : Table K}
private theorem cell (hb : b<t.width) (hi : i<t.width) :
    (row t b)[i]'(by simpa using hi)=t.at? (after t.width b i) := by
  have r := get hb hi
  rw [getElem?_pos (row t b) i (by simpa using hi)] at r;exact r

theorem write (hb : b<t.width) (hi : i<t.width) (v : Option (Pair K)) :
    row (t.put i v) b=(row t b).set (distance t.width b i) v := by
  apply List.ext_getElem (by simp)
  intro j h _
  have jb : j<t.width := by simpa using h
  rw [cell (t:=t.put i v) (by simpa using hb) (by simpa using jb),Table.put_width,
    List.getElem_set,cell hb jb]
  by_cases same : i=after t.width b j
  · have rank : distance t.width b i=j := by rw [same,distance_after hb jb]
    rw [if_pos rank,←same,Table.put_hit hi]
  · have ne : distance t.width b i≠j := fun eq => same (eq ▸ (after_distance hb hi).symm)
    rw [if_neg ne,Table.put_ne same]

private theorem swap (xs : List α) (i j r : Nat) (hi : i<xs.length) (hj : j<xs.length)
    (lo : r≤i) (other : r≤j) :
    (((xs.set i xs[j]).set j xs[i]).drop r).Perm (xs.drop r) := by
  have perm := List.set_set_perm hi hj
  apply (List.perm_append_left_iff (xs.take r)).mp
  rw [List.take_append_drop,←List.take_set_of_le (a:=xs[j]) lo,←List.take_set_of_le (a:=xs[i]) other,List.take_append_drop]
  exact perm
private theorem shifted (hb : b<t.width) (hi : i<t.width) (hj : j<t.width)
    (src : t.at? i=some x) (dst : t.at? j=none)
    (lo : r≤distance t.width b i) (other : r≤distance t.width b j) :
    (contents (t.move i j x) b r).Perm (contents t b r) := by
  have atI := distance_lt hb hi
  have atJ := distance_lt hb hj
  have s := swap (row t b) _ _ r (by simpa using atI) (by simpa using atJ) lo other
  rw [cell hb atI,cell hb atJ,after_distance hb hi,after_distance hb hj,src,dst] at s
  unfold contents Table.move
  rw [write (t:=t.put i none) (by simpa using hb) (by simpa using hj),write hb hi,Table.put_width]
  exact s.filterMap id

variable [KeyForm K] [DecidableEq K]
theorem retains (fuel : Nat) (c : Remove.Chain t b hole pos) (lo : r≤distance t.width b hole) :
    let u := (Remove.sweep fuel t hole pos).table
    u.at? b=none ∧ (contents u b r).Perm (contents t b r) := by
  induction fuel generalizing t hole pos with
  | zero => exact ⟨c.start,List.Perm.refl _⟩
  | succ fuel ih =>
    rw [Remove.sweep]
    cases h:t.at? (Remove.following t pos)
    · exact ⟨c.start,List.Perm.refl _⟩
    rename_i x
    let i := Remove.following t pos
    have hi : r≤distance t.width b i := by
      have rank := c.rank h
      have order_ := c.order
      unfold i;omega
    by_cases step : Remove.crosses t x.key hole i
    · simp only [show Remove.crosses t x.key hole (Remove.following t pos) from step,↓reduceIte]
      obtain ⟨cut,keys⟩ := ih (c.shift h step) (by simpa using hi)
      exact ⟨cut,keys.trans (shifted c.cut (Table.inside h) c.gap h c.empty hi lo)⟩
    · simp only [show ¬Remove.crosses t x.key hole (Remove.following t pos) from step,↓reduceIte]
      exact ih (c.keep h step) lo
end Vive.Core.Reference.Library.WordMap.Filter
