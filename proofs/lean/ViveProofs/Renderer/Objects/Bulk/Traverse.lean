-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Values
import ViveProofs.Renderer.Objects.Bulk.Path
import ViveProofs.Renderer.Objects.Bulk.Geometry

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable {p : Counter c g} {j : Job} {s : Slots} {base : Bases} {heap : Nat → Memory}
variable {save : Nat → Slots → Slots}

def Laps (p : Counter c g) (j : Job) (base : Bases) (s : Slots) (count : Nat)
    (save : Nat → Slots → Slots) (heap : Nat → Memory) :=
  ∀ k (t : Slots), k < count → Progress p j t (j.index k) → t[p.src]? = s[p.src]? → t.size = s.size →
    let u := save k t
    Path c base ⟨p.start,t,heap k⟩ ⟨p.inc,u,heap (k+1)⟩ ∧ Progress p j u (j.index k) ∧ u[p.src]? = s[p.src]?

def latch (p : Counter c g) (j : Job) (save : Nat → Slots → Slots) (k : Nat) (t : Slots) :=
  (save k t).set! p.cursor (some (.number (j.index (k+1))))

/-- When a lap overwrites the same scratch slots as its predecessor,
    the last lap determines their contents at the checked latch. -/
theorem Laps.through (body : Laps p j base s count save heap) (bound : count ≤ j.count)
    (size : ∀ k, (save k s).size = s.size)
    (last : ∀ k, latch p j save (k+1) (latch p j save k s) = latch p j save (k+1) s)
    (start : Progress p j s j.first) (k : Nat) (hit : k < count) :
    let t := latch p j save k s
    Path c base ⟨g.header,s,heap 0⟩ ⟨p.back,t,heap (k+1)⟩ ∧
      Progress p j t (j.index (k+1)) ∧ t[p.src]? = s[p.src]? := by
  have step {label : String} {t : Slots} (k : Nat) (hit : k < count)
      (point : Reaches c (.atom (g.branch p.start)) label) (pos : Progress p j t (j.index k))
      (src : t[p.src]? = s[p.src]?) (same : t.size = s.size) :
      let u := latch p j save k t
      Path c base ⟨label,t,heap k⟩ ⟨p.back,u,heap (k+1)⟩ ∧
        Progress p j u (j.index (k+1)) ∧ u[p.src]? = s[p.src]? := by
    have less := index_lt (Nat.lt_of_lt_of_le hit bound)
    have branch := walk (base := base) (m := heap k) point pos.branch
    rw [if_pos less] at branch
    obtain ⟨path,next,kept⟩ := body k t hit pos src same
    refine ⟨?_,next.next _,?_⟩
    · simp only [latch,index_succ]
      exact Path.trans branch (path.trans (walk p.advance (next.advance less)))
    · simpa [latch,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,p.fresh.2.2.1] using kept
  induction k with
  | zero => exact step 0 hit (.here p.first) (by simpa using start) rfl rfl
  | succ k prev =>
    obtain ⟨first,pos,src⟩ := prev (by omega)
    have next := step (k+1) hit p.again pos src (by simp [latch,size])
    rw [last] at next
    exact ⟨first.trans next.1,next.2⟩

end ViveProofs.Renderer.Objects.Bulk
