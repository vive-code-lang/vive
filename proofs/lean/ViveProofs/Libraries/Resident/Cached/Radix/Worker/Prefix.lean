-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Scatter

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

abbrev Round.total_ (r : Round) := below r.d r.n
def Round.processed (r : Round) (k j : Nat) := if j < k then r.total_ j else count r.d r.n j

def Round.scan (r : Round) (t : Indices) (k : Nat) (s : Bank) :=
  (r.bucket t k s).set 18 (reg (r.total_ k))

variable {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} (g : Layout p q) (r : Round)
  (after : r.EndAt p pol q m P)

include g after

private theorem complete_ (t : Indices) (hold : r.holds t) (bins : Holds t r.bins 256 (r.processed 256))
    (s : Bank) : PC p pol q 49 m (r.here t s) P := by
  have cur : r.cursors t 0 := fun i low => by rw [bins i low]; simp [cursor,Round.processed,Round.total_,low]
  refine At.write (g.body.site 49) 8 0 rfl ?_
  exact At.rebase (scatter g r after 0 (Nat.zero_le _) t hold cur (fun _ h => by omega)) rfl

private theorem sums (k : Nat) (lt : k < 256) (t : Indices) (hold : r.holds t)
    (bins : Holds t r.bins 256 (r.processed k)) (s : Bank) : PC p pol q 43 m (r.scan t k s) P := by
  let h := count r.d r.n k
  let v := r.total_ k
  let next_ := t.write (r.bins+k) v
  have room : r.bins+k < t.size := hold.room lt
  have fits := hold.fit r.width room
  have count_ : t.map (r.bins+k) = h := by simpa [Round.processed,chunk] using bins k lt
  have cast : r.processed (k+1) k = v := by simp [Round.processed,v]
  have written : Holds next_ r.bins 256 (r.processed (k+1)) := by
    unfold next_
    rw [←cast]
    exact bins.update room (cast ▸ r.fit (below_le ..)) (by
      intro j _ other
      unfold Round.processed
      split <;> split <;> first | rfl | omega)
  have summed : v.toUInt64 + h.toUInt64 = (r.total_ (k+1)).toUInt64 := (add _ _).trans (congrArg Nat.toUInt64 below_step.symm)
  refine At.compute (g.body.site 43) 16 (add r.bins k) rfl ?_
  refine load (g.body.site 44) t rfl rfl room fits count_ ?_
  refine Indices.store (g.body.site 45) t (j:=v) rfl rfl rfl room fits ?_
  refine At.compute (g.body.site 46) 18 summed rfl ?_
  refine At.compute (g.body.site 47) 14 (inc k) rfl ?_
  refine testLE (g.body.site 48) (show 256 < UInt64.size by decide) (show k+1 < UInt64.size by unfold UInt64.size; omega) rfl rfl ?_ ?_
  · intro stop
    have eq : k+1 = 256 := by omega
    exact At.rebase (complete_ g r after next_ hold.bucket (eq ▸ written)) rfl
  · intro more
    exact At.rebase (sums (k+1) more next_ hold.bucket written) rfl
termination_by 256-k

theorem prescan (t : Indices) (hold : r.holds t) (bins : Holds t r.bins 256 (count r.d r.n))
    (s : Bank) : PC p pol q 41 m (r.here t s) P := by
  refine At.write (g.body.site 41) 14 0 rfl ?_
  refine At.compute (g.body.site 42) 18 (congrArg Nat.toUInt64 (below_zero (d:=r.d) (n:=r.n)).symm) rfl ?_
  exact At.rebase (sums g r after 0 (by decide) t hold (fun i low => by rw [bins i low]; simp [Round.processed])) rfl

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
