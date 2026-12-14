-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Locate
import Vive.Core.Reference.Library.MapDisjoint.Model
import Vive.Core.Reference.Library.Collection.Storage

/-! Resolve every query against the same unmodified table. A miss
    has marker zero. Hits use the occupied position plus one. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint

structure Input (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  t : Table K
  valid : QueryKey.valid t
  read : Pair K → Value
  queries : Subarray Value
  key : Nat → K
  fit : queries.size<UInt64.size
  get : ∀ i<queries.size, queries[i]?=some (KeyForm.stored (key i))
  policy : RunPolicy

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
namespace Input
variable (r : Input K)
def n := r.queries.size
def map := r.t.owner r.read
def view := Collection.Store.slice r.queries
def query (i : Nat) (m : Memory := {}) : Borrow.Request K :=
  ⟨r.t,r.valid,r.read,r.key i,r.policy,m⟩
def hit (i : Nat) := (r.query i).hit.isSome
def marker (i : Nat) := if r.hit i then (r.query i).slot+1 else 0
def fresh (i : Nat) := !r.hit i || (List.range i).all (fun j => r.marker j != r.marker i)

def stop (r : Input K) (i : Nat) : Nat → Nat
  | 0 => i
  | left+1 => if r.fresh i then r.stop (i+1) left else i
def work (r : Input K) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (r.query i).work+i+2+r.work (i+1) left
def marks (r : Input K) : Nat → Array UInt64
  | 0 => Array.replicate r.n 0
  | i+1 => (r.marks i).set! i (r.marker i)

@[simp] theorem width (i) : (r.marks i).size=r.n := by
  induction i <;> simp [marks,Array.set!_eq_setIfInBounds, *]
theorem seen (h : j<i) (le : i≤r.n) : (r.marks i)[j]?=some (r.marker j) := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    by_cases eq : i=j
    · subst j;simp [marks,Array.set!_eq_setIfInBounds,show i<r.n by omega]
    · simpa [marks,Array.set!_eq_setIfInBounds,eq] using ih (by omega) (by omega)

theorem chosen (i) (h : r.hit i) :
    r.t.at? (r.query i).slot.toNat=some ⟨(r.query i).key,(r.query i).hit.getD 0⟩ := by
  have valid := QueryKey.full r.valid
  have fit := valid.cursor_fit (r.query i).key
  have key := valid.terminal (r.query i).key
  change r.t.at? (r.t.cursor (r.query i).key).toUInt64.toNat=_
  rw [UInt64.toNat_ofNat_of_lt' fit,key]
  change ((r.query i).hit.map _)=_
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp h
  simp [e]

theorem nonzero (h : r.hit i) : r.marker i≠0 := by
  have slot := Table.inside (r.chosen i h)
  have width := (QueryKey.full r.valid).layout.fits
  rw [marker,if_pos h]
  intro eq
  have := congrArg UInt64.toNat eq
  simp only [UInt64.toNat_add,UInt64.toNat_one,UInt64.toNat_zero] at this
  omega

theorem fresh_iff : r.fresh i=true ↔ ∀ j<i, r.hit i → r.marker j≠r.marker i := by
  by_cases h : r.hit i <;> simp [fresh,h,List.all_eq_true]

theorem complete (i left) : r.stop i left=i+left ↔ ∀ j, i≤j → j<i+left → r.fresh j := by
  induction left generalizing i with
  | zero => simp [stop]; omega
  | succ n ih =>
    by_cases h : r.fresh i
    · rw [stop,if_pos h,show i+(n+1)=i+1+n by omega,ih]
      exact ⟨fun ok j lo hi => by
        by_cases eq : j=i
        · simpa [eq]
        · exact ok j (by omega) hi,
        fun ok j lo hi => ok j (by omega) hi⟩
    · rw [stop,if_neg h]
      exact ⟨fun no => by omega,fun ok => (h (ok i (Nat.le_refl i) (by omega))).elim⟩

theorem distinct_positions : r.stop 0 r.n=r.n ↔
    ∀ i<r.n, ∀ j<i, r.hit i → r.hit j → (r.query j).slot≠(r.query i).slot := by
  have all_ := r.complete 0 r.n
  simp only [Nat.zero_add,Nat.zero_le,true_implies] at all_
  rw [all_]
  constructor
  · intro h i lt j earlier a b eq
    have ne := r.fresh_iff.mp (h i lt) j earlier a
    exact ne (by simp [marker,a,b,eq])
  · intro h i lt
    apply r.fresh_iff.mpr
    intro j earlier a eq
    by_cases b : r.hit j
    · apply h i lt j earlier a b
      have same := congrArg (· - 1) eq
      simpa [marker,a,b] using same
    · exact r.nonzero a (eq.symm.trans (by simp [marker,b]))

end Input
end Vive.Core.Reference.Library.WordMap.Disjoint
