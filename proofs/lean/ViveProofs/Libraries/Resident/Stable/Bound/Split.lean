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

include g in
private theorem pick (code : UInt64) (a : readArg (packed 16 s) (.reg 15) = .ok code)
    (b : readArg (packed 16 s) (.reg 7) = .ok (bit up))
    (keep : passed up code → PC p pol q 12 m s P) (stop : ¬passed up code → PC p pol q 14 m s P) :
    PC p pol q 9 m s P := by
  refine At.eq (g.body.site 9) code a (fun eq => keep (.inl eq)) ?_
  intro nz
  refine At.eq (g.body.site 10) _ b ?_ ?_
  · intro upper
    have allow : up = true := by cases up <;> simp_all [bit,RunEnd.bit]
    exact At.eq (g.body.site 11) code a (fun tie => keep (.inr ⟨tie,allow⟩)) (fun ne => stop (by simp [passed,nz,ne]))
  · intro lower
    have reject : up ≠ true := fun h => lower (by rw [h]; rfl)
    exact stop (by simp [passed,nz,reject])

include valid size inside comparison sorted in
theorem split (range : SearchAt w data lo hi pivot up l r) (index_ : Within l r k)
    (left : Next p pol q w m data lo hi pivot up (k+1) r)
    (right : Next p pol q w m data lo hi pivot up l k) (s : Bank) :
    PC p pol q 6 m ((state w data lo hi pivot up l r s).set 11 (reg k)) (result w data lo hi pivot up m) := by
  have hit := Nat.lt_of_lt_of_le index_.2 (Nat.le_trans range.high size)
  obtain ⟨_,ans,ran,reply⟩ := comparison pol m data valid k pivot hit inside
  refine At.clear (g.body.site 6) 15 rfl ?_
  refine At.call g.cmp (g.body.site 7) (·.set 15 (ans.map Value.word)) ran rfl
    (restore_set rfl) ?_
  cases ans with
  | none =>
    exact At.finish (g.body.site 18) (args w data lo hi pivot up none) rfl ⟨none,rfl,rfl,rfl,reply⟩
  | some code =>
    refine At.set (g.body.site 8) code rfl ?_
    refine pick g (up := up) code rfl rfl ?_ ?_
    · intro pass_
      refine At.bin (g.body.site 12) (inc k) rfl (At.jump (g.body.site 13) (At.jump (g.body.site 15) ?_))
      exact At.rebase (left (range.left sorted index_ (low reply pass_))) rfl
    · intro fail_
      refine At.set (g.body.site 14) k.toUInt64 rfl (At.jump (g.body.site 15) ?_)
      exact At.rebase (right (range.right sorted index_ (high reply fail_))) rfl

end Bound

end ViveProofs.Libraries.Resident.Stable
