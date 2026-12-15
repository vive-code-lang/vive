-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Bound.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Bound

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  {lo hi pivot l r k : Nat} {up : Bool} {data : Storage} (g : Layout p q)
  (valid : w.Valid data) (size : hi ≤ w.n) (inside : pivot < w.n)
  (comparison : Compares Window.cmpArgs p g.cmp.proc w)
  (sorted : OrderedRange w.order lo hi (w.read data))

include valid size inside comparison sorted in
theorem split (range : SearchAt w data lo hi pivot up l r) (index_ : Within l r k)
    (left : Next p pol q w m data lo hi pivot up (k+1) r)
    (right : Next p pol q w m data lo hi pivot up l k) (s : Bank) :
    PC p pol q 6 m ((state w data lo hi pivot up l r s).set 11 (reg k)) (result w data lo hi pivot up m) := by
  have hit := Nat.lt_of_lt_of_le index_.2 (Nat.le_trans range.high size)
  obtain ⟨_,ans,ran,reply⟩ := comparison pol m data valid k pivot hit inside
  refine At.clear (g.body.site 6) 14 rfl ?_
  refine At.call g.cmp (g.body.site 7) (·.set 14 (ans.map Value.word)) ran rfl
    (restore_set rfl) ?_
  cases ans with
  | none =>
    exact At.finish (g.body.site 15) (args w data lo hi pivot up none) rfl ⟨none,rfl,rfl,rfl,reply⟩
  | some code =>
    refine At.branch (g.body.site 8) (code = 0 ∨ (code = 1 ∧ up = true)) ?_ ?_ ?_
    · rcases reply.values with rfl | rfl | rfl <;> cases up <;> rfl
    · intro pass_
      refine At.bin (g.body.site 9) (inc k) rfl (At.jump (g.body.site 10) (At.jump (g.body.site 12) ?_))
      exact At.rebase (left (range.left sorted index_ (low reply pass_))) rfl
    · intro fail_
      refine At.set (g.body.site 11) k.toUInt64 rfl (At.jump (g.body.site 12) ?_)
      exact At.rebase (right (range.right sorted index_ (high reply fail_))) rfl

end Bound

end ViveProofs.Libraries.Resident.Stable
