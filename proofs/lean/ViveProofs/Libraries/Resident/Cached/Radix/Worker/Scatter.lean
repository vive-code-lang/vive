-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Code

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

def Round.emit (r : Round) (t : Indices) (i : Nat) :=
  (t.write (r.b+r.place i) (r.src i)).write (r.bins+r.d (r.src i)) (r.place i+1)

theorem Round.emitted (r : Round) (lt : i < r.n) (hold : r.holds t)
    (bins : r.cursors t i) (out : r.outputs t i) :
    r.holds (r.emit t i) ∧ r.cursors (r.emit t i) (i+1) ∧ r.outputs (r.emit t i) (i+1) := by
  let dst := t.write (r.b+r.place i) (r.src i)
  let k := r.d (r.src i)
  have here := r.permutes.bound i lt
  have place := hold.sides.flip.inside here
  have same : r.holds dst := hold.output here
  have bucket : r.cursors dst i := bins.keep (by intro j _; unfold Round.bins; omega)
  have count_ : cursor r.d r.n r.src (i+1) k = r.place i+1 := by rw [cursor_step,if_pos rfl]; rfl
  have size := same.room (r.bound (r.src i))
  refine ⟨same.bucket,?_,?_⟩
  · unfold Round.emit
    rw [←count_]
    exact bucket.update size (count_ ▸ r.fit here) (fun j _ ne => by rw [cursor_step,if_neg (Ne.symm ne),Nat.add_zero])
  intro j le
  have old := r.permutes.bound j (by omega)
  have below := hold.sides.flip.inside old
  change (dst.write (r.n+r.n+k) _).map (r.b+r.place j) = _
  rw [dst.kept (by omega)]
  by_cases now : j = i
  · subst j; exact t.at_write (hold.right here) (r.fit (Nat.le_of_lt (r.perm.bound _ lt)))
  have diff : r.place i ≠ r.place j := fun eq => now (r.permutes.unique i j lt (by omega) eq).symm
  exact (t.kept (by omega)).trans (out j (by omega))

variable {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} (g : Layout p q) (r : Round)
  (after : r.EndAt p pol q m P)

include g after

/-- Scatter indices in their current order. The written prefix uses
    each destination computed from the corresponding bin exactly once. -/
theorem scatter (i : Nat) (le : i ≤ r.n) (t : Indices) (hold : r.holds t)
    (bins : r.cursors t i) (out : r.outputs t i) (s : Bank) :
    PC p pol q 50 m (r.iterate t i s) P := by
  refine At.lt (g.body.site 50) (r.fit le) (r.fit (Nat.le_refl _)) rfl rfl ?_ ?_
  · intro lt
    let j := r.src i
    let k := r.d j
    let h := r.place i
    have valid : j < r.n := r.perm.bound i lt
    have known := r.bound j
    have left := hold.left lt
    have bucket : r.bins+k < t.size := hold.room known
    have right := hold.right (r.permutes.bound i lt)
    let val := words r.v j
    refine At.compute (g.body.site 51) 19 (add r.a i) rfl ?_
    refine load (g.body.site 52) t rfl rfl left (hold.fit r.width left) (hold.source _ lt) ?_
    refine g.keyAt.call r.key (g.body.site 53) (init := s 2) valid rfl rfl ?_
    refine At.compute (g.body.site 54) 14 (shifting val r.shift) rfl ?_
    refine At.drop (g.body.site 55) val rfl rfl ?_
    refine At.compute (g.body.site 56) 14 (byte_reg r.shift val) rfl ?_
    refine At.compute (g.body.site 57) 16 (add r.bins k) rfl ?_
    refine load (g.body.site 58) t rfl rfl bucket (hold.fit r.width bucket) (bins _ known) ?_
    refine At.compute (g.body.site 59) 19 (add r.b h) rfl ?_
    refine Indices.store (g.body.site 60) t (j:=j) rfl rfl rfl right (hold.fit r.width right) ?_
    refine At.compute (g.body.site 61) 18 (inc h) rfl ?_
    let dst := t.write (r.b+h) j
    refine Indices.store (g.body.site 62) dst (j:=h+1) rfl rfl rfl (show r.bins+k < dst.size by simpa [dst] using bucket)
      (hold.fit r.width bucket) ?_
    refine At.compute (g.body.site 63) 8 (inc i) rfl (At.jump (g.body.site 64) ?_)
    obtain ⟨arena,cursors,done⟩ := r.emitted lt hold bins out
    exact At.rebase (scatter (i+1) lt (r.emit t i) arena cursors done) rfl
  · intro no
    have eq : i = r.n := by omega
    exact At.rebase (after t hold (eq ▸ out)) rfl
termination_by r.n-i
decreasing_by change r.n - (i+1) < r.n - i; omega

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
