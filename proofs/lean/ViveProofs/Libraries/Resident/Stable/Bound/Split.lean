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
private theorem pick (code : UInt64) (a : readArg (packed 19 s) (.reg 9) = .ok code)
    (b : readArg (packed 19 s) (.reg 7) = .ok (bit up))
    (keep : passed up code → PC p pol q 14 m s P) (stop : ¬passed up code → PC p pol q 17 m s P) :
    PC p pol q 11 m s P := by
  refine At.eq (g.body.site 11) code a (fun eq => keep (.inl eq)) ?_
  intro nz
  refine At.eq (g.body.site 12) code a ?_ (fun ne => stop (by simp [passed,nz,ne]))
  intro tie
  refine At.eq (g.body.site 13) _ b ?_ ?_
  · intro upper
    exact keep (.inr ⟨tie,by cases up <;> simp_all [bit,RunEnd.bit]⟩)
  · intro lower
    apply stop
    rintro (yes | ⟨_,eq⟩)
    · exact nz yes
    · exact lower (by rw [eq]; rfl)

include valid size inside comparison sorted in
theorem split (range : SearchAt w data lo hi pivot up l r) (index_ : Within l r k)
    (left : Next p pol q w m data lo hi pivot up (k+1) r)
    (right : Next p pol q w m data lo hi pivot up l k) (s : Bank) :
    PC p pol q 10 m ((state w data lo hi pivot up l r s).set 12 (reg k)) (result w data lo hi pivot up m) := by
  have hit := Nat.lt_of_lt_of_le index_.2 (Nat.le_trans range.high size)
  obtain ⟨_,ans,ran,reply⟩ := comparison pol m data valid k pivot hit inside
  refine At.call g.cmp (g.body.site 10) (·.set 9 (ans.map Value.word)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ans with
  | none =>
    exact At.finish (g.body.site 22) (args w data lo hi pivot up none) rfl ⟨none,rfl,rfl,rfl,reply⟩
  | some code =>
    refine pick g (up := up) code rfl rfl ?_ ?_
    · intro pass_
      refine At.drop (g.body.site 14) code rfl rfl ?_
      refine At.compute (g.body.site 15) 10 (inc k) rfl (At.jump (g.body.site 16) ?_)
      exact At.rebase (left (range.left sorted index_ (low reply pass_))) rfl
    · intro fail_
      refine At.drop (g.body.site 17) code rfl rfl ?_
      refine At.write (g.body.site 18) 11 k.toUInt64 rfl (At.jump (g.body.site 19) ?_)
      exact At.rebase (right (range.right sorted index_ (high reply fail_))) rfl

end Bound

end ViveProofs.Libraries.Resident.Stable
