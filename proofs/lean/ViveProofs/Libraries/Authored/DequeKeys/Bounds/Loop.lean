-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Bounds.Shape

/-! During the search, `base+i` is a physical bucket and
    `offset+i` is the lower end of the logical interval. -/
namespace ViveProofs.Libraries.Authored.DequeKeys.Bounds
open Vive.Core Reference Library IndexedSort
open Slices.Bounds (Side)
variable (g : Worker rs p q ty) (r : Query g.key) (w : Run r.ring) {side : Side}

private theorem finish (answer : Answer r side (w.offset+i)) (s : Bank) :
    At p r.policy q 18 38 r.mem (position r side w i s) (post r side) := by
  have sub : (w.base+i).toUInt64-w.base.toUInt64 = i.toUInt64 := by rw [word_sub (by omega),Nat.add_sub_cancel_left]
  have sum : i.toUInt64+w.offset.toUInt64 = (w.offset+i).toUInt64 := by rw [add,Nat.add_comm]
  refine At.bin (g.body.site 38) sub rfl ?_
  refine At.bin (g.body.site 39) sum rfl ?_
  exact At.finish (g.body.site 40) (args r side (reg (w.offset+i))) rfl ⟨_,rfl,rfl,rfl,answer⟩

private theorem last (c : Cursor r side (w.offset+i) 1) (low : i < w.size) (s : Bank) :
    At p r.policy q 18 32 r.mem (state r side w i 1 s) (post r side) := by
  let b := g.body
  have valid : w.offset+i < r.ring.len := c.bound
  refine r.fetch (b.site 32) valid rfl (by rw [w.position i low]; rfl) ?_
  refine At.set (b.site 33) 1 rfl ?_
  refine g.invoke (b.site 34) (r.all _ valid) r.ready rfl (fun _ => rfl) ?_
  intro v rank
  refine Resident.dropRef (b.site 35) (r.ring.at_ (w.offset+i)) rfl ?_
  refine At.clear (b.site 47) 4 rfl ?_
  refine At.bin (b.site 36) (inc (w.base+i)) rfl ?_
  refine Slices.Bounds.select (side:=side) (i:=w.base+i) (j:=w.base+(i+1))
    (b.site 37) rank rfl rfl rfl rfl ?_ ?_
  · intro yes
    have accept := c.accept (k:=0) (j:=1) (by decide) yes (by decide) (by decide)
    exact At.rebase (finish g r w (i:=i+1) accept.done) rfl
  · intro no
    have reject := c.reject (k:=0) (j:=0) no (by decide) (by decide)
    exact At.rebase (finish g r w reject.done) rfl

private theorem shrink (i n : Nat) (s : Bank)
    (next : ∀ t, At p r.policy q 18 22 r.mem (state r side w i (n-n/2) t) (post r side)) :
    At p r.policy q 18 30 r.mem ((state r side w i n s).set 8 (reg (n/2))) (post r side) := by
  refine At.bin (g.body.site 30) (word_sub (Nat.div_le_self n 2)) rfl (At.jump (g.body.site 31) ?_)
  exact At.rebase next rfl

private theorem loop {i n : Nat} (c : Cursor r side (w.offset+i) n) (fit : i+n ≤ w.size)
    (positive : 0 < n) (s : Bank) :
    At p r.policy q 18 22 r.mem (state r side w i n s) (post r side) := by
  let b := g.body
  have width : n < 2^64 := by have := c.bound; have := r.valid.fits.2.2; omega
  refine At.lt (b.site 22) (i:=1) (by decide) width rfl rfl ?_ ?_
  · intro large
    let mid := i+n/2
    have low : mid < w.size := by omega
    have valid : w.offset+mid < r.ring.len := by have := w.logical; omega
    have sum : (w.base+i).toUInt64+(n/2).toUInt64 = (w.base+mid).toUInt64 := by rw [add,Nat.add_assoc]
    refine At.bin (b.site 23) (half width) rfl ?_
    refine At.bin (b.site 24) sum rfl ?_
    refine r.fetch (b.site 25) valid rfl (by rw [w.position mid low]; rfl) ?_
    refine At.set (b.site 26) 1 rfl ?_
    refine g.invoke (b.site 27) (r.all _ valid) r.ready rfl (fun _ => rfl) ?_
    intro v rank
    refine Resident.dropRef (b.site 28) (r.ring.at_ (w.offset+mid)) rfl ?_
    have more (j) (bound : j+(n-n/2) ≤ w.size) (h : Cursor r side (w.offset+j) (n-n/2)) : ∀ t,
        At p r.policy q 18 30 r.mem ((state r side w j n t).set 8 (reg (n/2))) (post r side) :=
      fun t => shrink g r w j n t (loop h bound (by omega))
    refine Slices.Bounds.select (side:=side) (i:=w.base+i) (j:=w.base+mid)
      (b.site 29) rank rfl rfl rfl rfl ?_ ?_
    · intro yes
      have hit : test r side (w.offset+i+n/2) := by rw [Nat.add_assoc]; exact yes
      have accept := c.accept (k:=n/2) (j:=n/2) (by omega) hit (by omega) (by omega)
      rw [Nat.add_assoc] at accept
      exact At.rebase (more mid (by omega) accept) rfl
    · intro no
      have miss : ¬test r side (w.offset+i+n/2) := by rw [Nat.add_assoc]; exact no
      exact At.rebase (more i (by omega) (c.reject (k:=n/2) miss (by omega) (by omega))) rfl
  · intro small
    have : n = 1 := by omega
    subst n
    exact last g r w c fit s
termination_by n

theorem search (selected : Cursor r side w.offset w.size) (s : Bank) :
    At p r.policy q 18 21 r.mem (state r side w 0 w.size s) (post r side) := by
  refine At.zero (g.body.site 21) w.size.toUInt64 rfl ?_ ?_
  · intro empty
    have fit : w.size < 2^64 := by have := w.logical; have := r.valid.fits.2.2; omega
    have z : w.size=0 := by simpa [UInt64.toNat_ofNat_of_lt' fit] using congrArg UInt64.toNat empty
    rw [z] at selected
    refine At.clear (g.body.site 44) 4 rfl ?_
    exact At.rebase (finish g r w (i:=0) selected.done) rfl
  · intro nz
    exact loop g r w (i:=0) selected (by omega) (Nat.pos_of_ne_zero (fun h => nz (by rw [h];rfl))) s

end ViveProofs.Libraries.Authored.DequeKeys.Bounds
