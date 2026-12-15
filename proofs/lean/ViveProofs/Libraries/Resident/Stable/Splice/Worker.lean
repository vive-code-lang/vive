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
private theorem middle :
    Produces p pol (Machine.frame g.join_.proc (args w xs lo mid hi)) m (result w xs lo mid hi m) := by
  refine Produces.start g.joinBody (s := base w xs lo mid hi Bank.empty) (n := 11) ?_ rfl
  have top := h.size
  obtain ⟨_,v,ran,post⟩ := cmp.direct pol m xs h.valid (mid-1) mid (by omega) (by omega)
  refine At.bin (g.joinBody.site 0) (word_sub (show 1 ≤ mid by omega)) rfl ?_
  refine At.call g.cmp (g.joinBody.site 1) (·.set 8 (v.map Value.word)) ran rfl
    (restore_set rfl) ?_
  cases v with
  | none => exact done (g.joinBody.site 11) rfl (.no h.valid .same post)
  | some code =>
    refine At.eq (g.joinBody.site 2) code rfl ?_ ?_
    · intro lt
      have lower := Bound.high (up := true) post (by simp [Bound.passed,lt])
      exact At.rebase (out_of_order g more cmp h l r lower) rfl
    · intro le
      exact done (g.joinBody.site 10) rfl (.yes h.valid .same (h.facing.enough (post.left.mp le)))

include g more cmp h in
private theorem prepare (s : Bank) : At p pol t.proc 7 0 m (base w xs lo mid hi s) (result w xs lo mid hi m) := by
  have a := h.facing.lower
  have b := h.facing.upper
  have high := Nat.lt_of_le_of_lt h.size w.sized
  have mid_ := Nat.lt_of_le_of_lt b high
  refine testEq (g.entry.site 0) rfl rfl (Nat.lt_of_le_of_lt a mid_) mid_ ?_ ?_
  · intro e; exact done (g.entry.site 3) rfl (.yes h.valid .same (h.facing.empty (.inl e)))
  · intro left_
    refine testEq (g.entry.site 1) rfl rfl mid_ high ?_ ?_
    · intro e; exact done (g.entry.site 3) rfl (.yes h.valid .same (h.facing.empty (.inr e)))
    · intro right_
      obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,post⟩ := middle g more cmp h (by omega) (by omega)
      refine At.call g.join_ (g.entry.site 2) (·.set 0 (w.root ys)) ran rfl (restore_set rfl) ?_
      cases ok <;> exact done (g.entry.site _) rfl post

include g more cmp in
private theorem call : Merges p pol t w m lo mid hi := by
  intro data valid
  have out : Produces p pol (Machine.frame t.proc (args w data lo mid hi)) m (result w data lo mid hi m) := by
    exact Produces.start g.entry (prepare g more cmp valid Bank.empty) rfl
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
