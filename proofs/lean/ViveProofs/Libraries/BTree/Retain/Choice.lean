-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

abbrev Choice := Nat → Option Value

namespace State

def save (u : State) (v : Arena) (i : Nat) (x : Value) : State :=
  {u.keep v i with cells := u.cells.set! (v.slot i) (some (.record [v.key i,x]))}

def decide (u : State) (v : Arena) (i : Nat) : Option Value → State
  | none => u.take v i
  | some x => u.save v i x

theorem unchanged (hit : holds u v i) : u.save v i (v.value i) = u.keep v i := by
  have same : u.cells.set! (v.slot i) (some (v.pair i)) = u.cells := by
    apply Array.ext_getElem?
    intro j
    unfold holds at hit
    by_cases eq : v.slot i = j
    · subst j
      have low := (Array.getElem?_eq_some_iff.mp hit).choose
      simp [low,hit]
    · simp [eq]
  unfold save
  unfold Store.pair at same
  rw [same]
  rfl

end State

/-- Choices are indexed by original rank. A missing value removes
    the binding. Unvisited ranks never depend on the choice. -/
def scan (v : Arena) (f : Choice) : Nat → State
  | 0 => State.init v
  | k+1 => (scan v f k).decide v k (f k)

def binding (v : Arena) (f : Choice) (k i : Nat) : Option Value :=
  if i < k then (f i).map (fun val => .record [v.key i,val]) else some (v.pair i)

def kept (f : Choice) : Nat → Nat
  | 0 => 0
  | k+1 => kept f k + (f k).isSome.toNat

structure Prefix (v : Arena) (f : Choice) (k : Nat) (u : State) : Prop where
  width : u.cells.size = v.cells.size
  links : v.links.Same u.links
  count : u.n = kept f k + (v.n-k)
  here : ∀ i, i < v.n → u.cells[v.slot i]? = some (binding v f k i)
  other : ∀ j, (∀ i, i < v.n → v.slot i ≠ j) → u.cells[j]? = v.cells[j]?

namespace Prefix

variable {v : Arena} {f : Choice} {k : Nat} {u : State}

theorem holds (h : Prefix v f k u) (live : i < v.n) (later : k ≤ i) : u.holds v i := by
  simpa [State.holds,binding,Nat.not_lt.mpr later] using h.here i live

theorem room (h : Prefix v f k u) (space : v.cells.size ≤ v.links.size) (live : i < v.n) :
    v.slot i < u.links.size := by
  rw [h.links.size]
  exact Nat.lt_of_lt_of_le (v.inside live) space

private theorem step (h : Prefix v f k u) (live : k < v.n) :
    Prefix v f (k+1) (u.decide v k (f k)) := by
  have low : v.slot k < u.cells.size := h.width.symm ▸ v.inside live
  have write : (u.decide v k (f k)).cells = u.cells.set! (v.slot k) (binding v f (k+1) k) := by
    cases eq : f k <;> simp [binding,eq,State.decide,State.take,State.hole,State.save]
  refine ⟨by simp [write,h.width],h.links.trans ?_,?_,?_,?_⟩
  · cases f k <;> exact ⟨rfl,Resident.Stable.Indices.size_write⟩
  · cases eq : f k <;> simp [State.decide,State.take,State.hole,State.save,State.keep,h.count,kept,eq] <;> omega
  · intro i inside
    by_cases eq : k = i
    · subst i; simp [write,low]
    have diff : v.slot k ≠ v.slot i := fun x => eq (v.unique _ _ live inside x)
    have prev : (i < k+1) = (i < k) := propext (by omega)
    simp [write,diff,h.here i inside,binding,prev]
  · intro j miss
    simp [write,miss k live,h.other j miss]

theorem scanned (v : Arena) (f : Choice) (ok : k ≤ v.n) : Prefix v f k (scan v f k) := by
  induction k with
  | zero =>
    refine ⟨rfl,.refl _,by simp [scan,State.init,Sparse.init,kept],?_,fun _ _ => rfl⟩
    exact fun i live => v.resident i live
  | succ k ih => exact (ih (by omega)).step (by omega)

end Prefix

end Retain

end ViveProofs.Libraries.BTree
