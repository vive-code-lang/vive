-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Splice.Extremes

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Splice

variable {p : Checked} {pol : RunPolicy} {t : Target p} {w : Window} {m : Memory}
  {xs ys : Storage} {lo mid hi a b : Nat} (g : Layout p t)
  (more : Smaller p pol t w m (hi-lo))
  (cmp : Comparisons g w) (h : Ready w xs lo mid hi)
  (l : lo < mid) (r : mid < hi)

include g more cmp h l r in
private theorem middle (s : Bank) : PC p pol t 7 m (state w xs lo mid hi s) (result w xs lo mid hi m) := by
  have top := h.size
  obtain ⟨_,v,ran,post⟩ := cmp.direct pol m xs h.valid (mid-1) mid (by omega) (by omega)
  refine At.compute (g.body.site 7) 7 (word_sub (show 1 ≤ mid by omega)) rfl ?_
  refine At.call g.cmp (g.body.site 8) (·.set 8 (v.map Value.word)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases v with
  | none => exact reject g h.valid post rfl
  | some code =>
    refine At.eq (g.body.site 9) code rfl ?_ ?_
    · intro lt
      have lower := Bound.high (up := true) post (by simp [Bound.passed,lt])
      refine At.drop (g.body.site 10) code rfl rfl ?_
      exact At.rebase (out_of_order g more cmp h l r lower) rfl
    · intro le
      exact done (g.body.site 36) rfl (.yes h.valid .same (h.facing.enough (post.left.mp le)))

include g more cmp h in
private theorem prepare (s : Bank) : PC p pol t 5 m (state w xs lo mid hi s) (result w xs lo mid hi m) := by
  have a := h.facing.lower
  have b := h.facing.upper
  have high := Nat.lt_of_le_of_lt h.size w.sized
  have mid_ := Nat.lt_of_le_of_lt b high
  refine testEq (g.body.site 5) rfl rfl (Nat.lt_of_le_of_lt a mid_) mid_ ?_ ?_
  · intro e; exact done (g.body.site 36) rfl (.yes h.valid .same (h.facing.empty (.inl e)))
  · intro left_
    refine testEq (g.body.site 6) rfl rfl mid_ high ?_ ?_
    · intro e; exact done (g.body.site 36) rfl (.yes h.valid .same (h.facing.empty (.inr e)))
    · intro right_; exact middle g more cmp h (by omega) (by omega) s

include g more cmp in
private theorem call : Merges p pol t w m lo mid hi := by
  intro data valid
  have out : Produces p pol (Machine.frame t.proc (args w data lo mid hi)) m (result w data lo mid hi m) := by
    refine Produces.start g.body (s := base w data lo mid hi Bank.empty) (n := 21) ?_ (by
      apply Array.toList_inj.mp
      simp only [args,Array.toList_append,Array.toList_replicate,packed,List.toList_toArray]
      rfl)
    refine At.write (g.body.site 0) 19 0 rfl ?_
    refine At.write (g.body.site 1) 20 1 rfl ?_
    refine At.write (g.body.site 2) 16 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 3) 17 mid.toUInt64 rfl ?_
    refine At.write (g.body.site 4) 18 hi.toUInt64 rfl ?_
    exact At.rebase (prepare g more cmp valid) rfl
  obtain ⟨fuel,ok,_,_,ran,ys,rfl,rfl,post⟩ := out
  exact ⟨fuel,ok,ys,ran,post⟩

include g cmp in
/-- Merge adjacent sorted runs of complete residents. The division
    uses strict crossings, so partial progress preserves tie order. -/
theorem worker (lo mid hi : Nat) : Merges p pol t w m lo mid hi := by
  have recurs : Smaller p pol t w m (hi-lo) := fun l c r _ => worker l c r
  exact call g recurs cmp
termination_by hi-lo

end Splice

end ViveProofs.Libraries.Resident.Stable
