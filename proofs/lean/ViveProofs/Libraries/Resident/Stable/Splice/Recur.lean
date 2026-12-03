-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Splice.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Splice

variable {p : Checked} {pol : RunPolicy} {t : Target p} {w : Window} {m : Memory}
  {xs ys : Storage} {lo mid hi a b : Nat} (g : Layout p t)
  (more : Smaller p pol t w m (hi-lo))

variable (low : lo < boundary a mid b) (high : boundary a mid b < hi) (top : hi ≤ w.n)
  (blocks : Blocks w.order (w.read xs) lo a (boundary a mid b) b hi)

include g more low high top blocks in
private theorem second (one : Completed w xs ys lo (boundary a mid b) true) (s : Bank) :
    PC p pol t 35 m (split w ys lo mid hi a b s) (result w xs lo mid hi m) := by
  let k := boundary a mid b
  have ready : Ready w ys k b hi := ⟨one.valid,blocks.next one.motion,top⟩
  obtain ⟨_,ok,zs,ran,two⟩ := more k b hi (by unfold k; omega) ys ready
  have before := (one.motion.extend (Nat.le_refl _) (Nat.le_of_lt high)).trans
    (two.motion.extend (Nat.le_of_lt low) (Nat.le_refl _))
  refine At.call t (g.body.site 35) (·.set 0 (w.root zs)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false => exact done (g.body.site 37) rfl (.no two.valid before (two.refused rfl))
  | true =>
    have sorted := blocks.collect one.motion two.motion (one.sorted rfl) (two.sorted rfl)
    exact done (g.body.site 36) rfl (.yes two.valid before sorted)

include g more low high top blocks in
private theorem first (valid : w.Valid xs) (s : Bank) :
    PC p pol t 34 m (split w xs lo mid hi a b s) (result w xs lo mid hi m) := by
  let k := boundary a mid b
  have ready : Ready w xs lo a k := ⟨valid,blocks.one,Nat.le_trans (Nat.le_of_lt high) top⟩
  obtain ⟨_,ok,ys,ran,post⟩ := more lo a k (by unfold k; omega) xs ready
  refine At.call t (g.body.site 34) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false =>
    have moves := post.motion.extend (Nat.le_refl _) (Nat.le_of_lt high)
    exact done (g.body.site 37) rfl (.no post.valid moves (post.refused rfl))
  | true => exact At.rebase (second g more low high top blocks post) rfl

include g more in
theorem divide (h : Ready w xs lo mid hi) (cut : SplitAt w.order (w.read xs) lo mid hi a b) (s : Bank) :
    PC p pol t 31 m (cuts w xs lo mid hi a b s) (result w xs lo mid hi m) := by
  obtain ⟨_,ys,ran,live,edits,changed⟩ := Rotate.worker (pol := pol) (m := m) g.rotation h.valid cut.before cut.after
    (Nat.le_trans cut.right h.size)
  have moved := (Rotate.motion cut.before cut.after cut.inner changed edits).extend cut.left cut.right
  have groups : Blocks w.order (w.read ys) lo a (boundary a mid b) b hi := by rw [changed]; exact SplitAt.parts h.facing cut
  refine At.call g.rotate_ (g.body.site 31) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 6)
    (restore_set (by simp) rfl) ?_
  refine At.compute (g.body.site 32) 12 (word_sub cut.after) rfl ?_
  refine At.compute (g.body.site 33) 15 (add a (b-mid)) rfl ?_
  refine At.weaken (At.rebase (first g more cut.lower cut.upper h.size groups live) rfl) ?_
  intro ok fields mem post
  obtain ⟨zs,same,memory,next⟩ := post
  exact ⟨zs,same,memory,next.prior moved⟩

end Splice

end ViveProofs.Libraries.Resident.Stable
