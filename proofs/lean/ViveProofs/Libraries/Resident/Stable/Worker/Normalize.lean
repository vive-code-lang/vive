-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.State

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

def localResult (w : Window) (m : Memory) : Post := fun ok slots final_ =>
  ∃ ys, slots = w.childArgs ys ∧ final_ = m ∧ Completed w w.initial ys 0 w.n ok

include cmp in
private theorem join {xs ys : Storage} (one : Completed w w.initial xs 0 r.cut true) (two : Completed w xs ys r.cut w.n true)
    (s : Bank) : PC p pol q 34 m (parts w ys r s) (localResult w m) := by
  have high := Nat.le_of_lt r.active
  have motion := (one.motion.extend (Nat.le_refl _) high).trans (two.motion.extend (Nat.zero_le _) (Nat.le_refl _))
  have face : Facing w.order (w.read ys) 0 r.cut w.n :=
    ⟨Nat.zero_le _,high,(one.sorted rfl).other two.motion.edits (.inr (Nat.le_refl _)),two.sorted rfl⟩
  obtain ⟨_,ok,zs,ran,post⟩ := Splice.worker (pol := pol) (m := m) g.joining cmp.joining _ _ _ ys
    ⟨two.valid,face,Nat.le_refl _⟩
  refine At.call g.splice (g.body.site 34) (·.set 0 (w.root zs)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false => exact At.finish (g.body.site 41) (w.childArgs zs) rfl ⟨zs,rfl,rfl,post.prior motion⟩
  | true => exact At.finish (g.body.site 35) (w.childArgs zs) rfl ⟨zs,rfl,rfl,post.prior motion⟩

variable (terminal : r.end_ = w.n)

include cmp terminal in
private theorem second {xs : Storage} (one : Completed w w.initial xs 0 r.cut true) (s : Bank) :
    PC p pol q 32 m (parts w xs r s) (localResult w m) := by
  have after (i) (low : r.cut ≤ i) := one.motion.edits.outside (k := i) (by unfold Within; omega)
  have other : NaturalRun.Chain w.order (w.read xs) r.right r.cut w.n := by
    intro i j a b c
    rw [after i a,after j (by omega)]
    exact r.full terminal i j a b c
  refine test (g.body.site 32) (flag := r.right) rfl ?_ ?_
  · intro h
    rw [h] at other
    exact join g cmp r one (forward one.valid other) s
  · intro h
    rw [h] at other
    obtain ⟨_,ys,ran,ready,edits,change⟩ := Reverse.worker (pol := pol) (m := m) g.reverse_ one.valid
      (Nat.le_of_lt r.active) (Nat.le_refl _)
    refine At.call g.rev (g.body.site 33) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
      (restore_set (by simp) rfl) ?_
    exact At.rebase (join g cmp r one (backward ready other edits change)) rfl

include cmp terminal valid in
theorem normalize (s : Bank) : PC p pol q 30 m (parts w w.initial r s) (localResult w m) := by
  have initial := r.first.chain
  refine test (g.body.site 30) (flag := r.left) rfl ?_ ?_
  · intro h
    rw [h] at initial
    exact second g cmp r terminal (forward valid initial) s
  · intro h
    rw [h] at initial
    obtain ⟨_,ys,ran,ready,edits,change⟩ := Reverse.worker (pol := pol) (m := m) g.reverse_ valid
      (Nat.zero_le _) (Nat.le_of_lt r.active)
    refine At.call g.rev (g.body.site 31) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
      (restore_set (by simp) rfl) ?_
    exact At.rebase (second g cmp r terminal (backward ready initial edits change)) rfl

end Sorting

end ViveProofs.Libraries.Resident.Stable
