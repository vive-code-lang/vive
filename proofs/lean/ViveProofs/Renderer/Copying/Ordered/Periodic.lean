-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Prefix

/-! With disjoint ranges or a direction that preserves every future
    source byte, the snapshots read the initial heap. In the other
    direction an element at most as wide as the displacement reads
    each affected byte from a complete preceding element. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {k w : Nat} {seed : Bytes α}

def input (r : Region) (seed : Bytes α) := seed ∘ r.point r.src

theorem independent (safe : r.independent) (n : k*w = r.n) :
    original r w k seed = r.whole.snapshot seed := by
  have step : Extends r seed (input r seed) w := by
    intro done heap held part i hi
    exact held.outside _ (fun j prev => ahead safe (by omega) (by omega))
  have whole : Prefix r seed (input r seed) r.n (r.whole.snapshot seed) := by
    have full : 0+r.n ≤ r.n := by omega
    have reached := (Prefix.start (r := r) (seed := seed) (want := input r seed)).step
      (src := r.src) full full (fun _ _ => rfl)
    simpa [Region.part,Region.whole] using reached
  exact (Prefix.all step n).unique whole

def repeated (r : Region) (seed : Bytes α) := fun i => input r seed (i % r.distance)

theorem periodic (stride : w ≤ r.distance) (n : k*w = r.n) :
    Prefix r seed (repeated r seed) r.n (original r w k seed) := by
  refine Prefix.all ?_ n
  intro done heap held part i hi
  by_cases first : done+i < r.distance
  · rw [held.outside _ (fun j prev => initial first (by omega) (by omega))]
    simp [repeated,input,Nat.mod_eq_of_lt first]
  · rw [delayed (by omega) (by omega) (by omega),held.seen _ (by omega)]
    unfold repeated
    rw [←Nat.mod_eq_sub_mod (show done+i ≥ r.distance by omega)]

theorem seedPrefix (h : r.distance ≤ r.n) :
    Prefix r seed (repeated r seed) r.distance ((r.lane 0 r.distance).snapshot seed) := by
  have fit : 0+r.distance ≤ r.n := by omega
  have read : ∀ i < r.distance, seed (r.point r.src (0+i)) = repeated r seed (0+i) := by
    intro i hi
    simp [repeated,input,Nat.mod_eq_of_lt hi]
  simpa [Region.lane] using Prefix.start.step fit fit read

theorem duplicate (p : Prefix r seed (repeated r seed) done heap) (multiple : done % r.distance = 0)
    (fits : done+count ≤ r.n) (available : count ≤ done) :
    Prefix r seed (repeated r seed) (done+count) ((r.repeatFrom done count).snapshot heap) := by
  apply p.step fits (by omega)
  intro i hi
  rw [p.seen _ (by omega)]
  unfold repeated
  rw [Nat.add_mod done, multiple]
  simp

end ViveProofs.Renderer.Copying.Ordered
