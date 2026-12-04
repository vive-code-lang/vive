-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Prefix

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} (g : Layout p q) (r : Round)
  (after : r.EndAt p pol q m P)

include g after

private theorem histogram (i : Nat) (le : i ≤ r.n) (t : Indices) (hold : r.holds t)
    (bins : Holds t r.bins 256 (count r.d i)) (s : Bank) : PC p pol q 32 m (r.iterate t i s) P := by
  refine At.lt (g.body.site 32) (r.fit le) r.v.limit rfl rfl ?_ ?_
  · intro lt
    change i < r.n at lt
    let val := words r.v i
    let k := r.d i
    let h := count r.d i k
    let out := t.write (r.bins+k) (h+1)
    have room : r.bins+k < t.size := hold.room (r.bound i)
    have fits := hold.fit r.width room
    have cast : count r.d (i+1) k = h+1 := by rw [count_step,if_pos rfl]
    have totals : Holds out r.bins 256 (count r.d (i+1)) := by
      unfold out
      rw [←cast]
      exact bins.update room (r.fit (Nat.le_trans (count_le ..) lt)) (by
        intro j _ other
        rw [count_step,if_neg (Ne.symm other),Nat.add_zero])
    refine g.keyAt.call r.key (g.body.site 33) (init:=s 2) lt rfl rfl ?_
    refine At.compute (g.body.site 34) 15 (shifting val r.shift) rfl ?_
    refine At.drop (g.body.site 35) val rfl rfl ?_
    refine At.compute (g.body.site 36) 15 (byte_reg r.shift val) rfl ?_
    refine At.compute (g.body.site 37) 17 (add r.bins k) rfl ?_
    refine load (g.body.site 38) t rfl rfl room fits (bins k (r.bound i)) ?_
    refine At.compute (g.body.site 39) 18 (inc h) rfl ?_
    refine Indices.store (g.body.site 40) t (j:=h+1) rfl rfl rfl room fits ?_
    refine At.compute (g.body.site 41) 9 (inc i) rfl (At.jump (g.body.site 42) ?_)
    exact At.rebase (histogram (i+1) lt out hold.bucket totals) rfl
  · intro no
    change ¬i < r.n at no
    have eq : i = r.n := by omega
    exact At.rebase (prescan g r after t hold (eq ▸ bins)) rfl
termination_by r.n-i
decreasing_by change r.n - (i+1) < r.n - i; omega

private theorem init (k : Nat) (lt : k < 256) (t : Indices) (hold : r.holds t)
    (bins : Holds t r.bins k (count r.d 0)) (s : Bank) : PC p pol q 27 m (r.bucket t k s) P := by
  have room : r.bins+k < t.size := hold.room lt
  let next_ := t.write (r.bins+k) 0
  have written : Holds next_ r.bins (k+1) (count r.d 0) := bins.more room (show 0 < UInt64.size by decide)
  refine At.compute (g.body.site 27) 17 (add r.bins k) rfl ?_
  refine Indices.store (g.body.site 28) t (j:=0) rfl rfl rfl room (hold.fit r.width room) ?_
  refine At.compute (g.body.site 29) 15 (inc k) rfl ?_
  refine testLE (g.body.site 30) (show 256 < UInt64.size by decide) (show k+1 < UInt64.size by unfold UInt64.size; omega)
    rfl rfl ?_ ?_
  · intro stop
    have eq : k+1 = 256 := by omega
    refine At.write (g.body.site 31) 9 0 rfl ?_
    exact At.rebase (histogram g r after 0 (Nat.zero_le _) next_ hold.bucket (eq ▸ written)) rfl
  · intro more
    exact At.rebase (init (k+1) more next_ hold.bucket written) rfl
termination_by 256-k

theorem prepare (t : Indices) (hold : r.holds t) (s : Bank) : PC p pol q 26 m (r.here t s) P := by
  refine At.write (g.body.site 26) 15 0 rfl ?_
  exact At.rebase (init g r after 0 (by decide) t hold Holds.empty) rfl

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
