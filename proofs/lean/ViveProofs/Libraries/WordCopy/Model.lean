-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices

namespace ViveProofs.Libraries.WordCopy

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def fits (w : Indices) (src dst n : Nat) := src+n ≤ w.size ∧ dst+n ≤ w.size
def region (dst lo hi i : Nat) := dst+lo ≤ i ∧ i < dst+hi

/-- Values come from the input table at call time, including
    when the two intervals overlap. -/
structure Copied (old out : Indices) (src dst lo hi : Nat) : Prop where
  id_ : out.id_ = old.id_
  size : out.size = old.size
  entry : ∀ i, lo ≤ i → i < hi → out.map (dst+i) = old.map (src+i)
  outside : ∀ i, ¬region dst lo hi i → out.map i = old.map i

namespace Copied

theorem empty (w : Indices) : Copied w w src dst i i :=
  ⟨rfl,rfl,by omega,fun _ _ => rfl⟩

theorem identity (w : Indices) : Copied w w src src 0 n :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

def write (u : Indices) (src dst i : Nat) := u.write (dst+i) (u.map (src+i))

private theorem step (h : Copied w u src dst l r) (low : dst+j < u.size) (source : ¬region dst l r (src+j))
    (add : ∀ i, lo ≤ i ∧ i < hi ↔ l ≤ i ∧ i < r ∨ i=j) :
    Copied w (write u src dst j) src dst lo hi := by
  refine ⟨h.id_,Indices.size_write.trans h.size,?_,?_⟩
  · intro i a b
    by_cases eq : i=j
    · subst i; exact (u.at_write low (u.sized _)).trans (h.outside _ source)
    have old := (add i).mp ⟨a,b⟩
    exact (u.kept (by omega)).trans (h.entry _ (by omega) (by omega))
  intro i other
  have point := (add j).mpr (.inr rfl)
  have prior := add (i-dst)
  unfold region at other
  exact (u.kept (by omega)).trans (h.outside _ (by unfold region;omega))

theorem forward (h : Copied w u src dst 0 j) (ok : fits w src dst n) (less : dst ≤ src) (live : j < n) :
    Copied w (write u src dst j) src dst 0 (j+1) := by
  have := h.size
  unfold fits at ok
  exact h.step (by omega) (by unfold region;omega) (by intro;omega)

theorem back (h : Copied w u src dst (j+1) n) (ok : fits w src dst n) (less : src ≤ dst) (live : j < n) :
    Copied w (write u src dst j) src dst j n := by
  have := h.size
  unfold fits at ok
  exact h.step (by omega) (by unfold region;omega) (by intro;omega)

end Copied

inductive Outcome (w : Indices) (src dst n : Nat) : Bool → Indices → Prop where
  | done (valid : fits w src dst n) (change : Copied w out src dst 0 n) : Outcome w src dst n true out
  | denied (bad : ¬fits w src dst n) : Outcome w src dst n false w

end ViveProofs.Libraries.WordCopy
