-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Cached.Radix.Digit

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

open Stable (Indices Plan IndexMap)

abbrev space (n : Nat) := n+n+256
abbrev supported (n : Nat) := n ≤ 9223372036854775679

theorem space_fits : supported n ↔ space n < UInt64.size := by
  unfold space supported UInt64.size
  omega

def Sides (n a b : Nat) := (a = 0 ∧ b = n) ∨ (a = n ∧ b = 0)

theorem Sides.flip (h : Sides n a b) : Sides n b a := by unfold Sides at *; omega

theorem Sides.inside (h : Sides n a b) (low : i < n) : a+i < n+n := by unfold Sides at *; omega

theorem Sides.distinct (h : Sides n a b) (x : i < n) (y : j < n) : a+i ≠ b+j := by unfold Sides at *; omega

def chunk (t : Indices) (base : Nat) : IndexMap := fun i => t.map (base+i)
def Holds (t : Indices) (base size : Nat) (f : IndexMap) := ∀ i, i < size → chunk t base i = f i

theorem Holds.refl (t : Indices) (base n) : Holds t base n (chunk t base) := fun _ _ => rfl

theorem Holds.empty : Holds t base 0 f := fun _ low => by omega

theorem Holds.more {t : Indices} (h : Holds t base i f) (low : base+i < t.size) (fit : f i < UInt64.size) :
    Holds (t.write (base+i) (f i)) base (i+1) f := by
  intro k a
  by_cases here : k = i
  · subst k; exact t.at_write low fit
  unfold chunk
  rw [t.kept (by omega)]
  exact h k (by omega)

theorem Holds.keep {t : Indices} (h : Holds t base n f) (apart : ∀ i, i < n → pos ≠ base+i) :
    Holds (t.write pos val) base n f := by
  intro i low
  unfold chunk
  rw [t.kept (apart _ low)]
  exact h i low

theorem Holds.bins {t : Indices} (h : Holds t base n f) (s : Sides n base dst) :
    Holds (t.write (n+n+k) val) base n f :=
  h.keep fun _ low => by have := s.inside low; omega

theorem Holds.update {t : Indices} (h : Holds t base n f) (low : base+k < t.size) (fit : g k < UInt64.size)
    (off : ∀ i, i < n → i ≠ k → g i = f i) : Holds (t.write (base+k) (g k)) base n g := by
  intro j inside
  by_cases same : j = k
  · subst j; exact t.at_write low fit
  · unfold chunk; rw [t.kept (by omega),off j inside same]; exact h j inside

structure Arena (n : Nat) (a b : Nat) (orig t : Indices) (src : IndexMap) : Prop where
  same : orig.Same t
  size : t.size = space n
  sides : Sides n a b
  source : Holds t a n src

theorem Arena.bucket {t : Indices} (g : Arena n a b orig t src) : Arena n a b orig (t.write (n+n+k) val) src :=
  ⟨g.same.trans ⟨rfl,Indices.size_write⟩,by simp [g.size],g.sides,g.source.bins g.sides⟩

theorem Arena.output {t : Indices} (g : Arena n a b orig t src) (k : j < n) : Arena n a b orig (t.write (b+j) val) src :=
  ⟨g.same.trans ⟨rfl,Indices.size_write⟩,by simp [g.size],g.sides,g.source.keep (fun _ h => g.sides.flip.distinct k h)⟩

theorem Arena.flip {t : Indices} (g : Arena n a b orig t src) : Arena n b a orig t (chunk t b) :=
  ⟨g.same,g.size,g.sides.flip,Holds.refl t b n⟩

theorem Arena.room {t : Indices} (g : Arena n a b orig t src) (k : j < 256) : n+n+j < t.size := by
  rw [g.size]; exact Nat.add_lt_add_left k _

theorem Arena.left {t : Indices} (g : Arena n a b orig t src) (k : j < n) : a+j < t.size := by
  rw [g.size]; exact Nat.lt_of_lt_of_le (g.sides.inside k) (Nat.le_add_right ..)

theorem Arena.right {t : Indices} (g : Arena n a b orig t src) (k : j < n) : b+j < t.size := g.flip.left k

theorem Arena.fit {t : Indices} (g : Arena n a b orig t src) (valid : supported n) (lt : i < t.size) : i < UInt64.size :=
  Nat.lt_trans lt (g.size ▸ space_fits.mp valid)

end ViveProofs.Libraries.Resident.Cached.Radix
