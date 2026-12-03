-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Admission

/-! Adjacent result pointers can be checked as a single range. The
    rendered comparisons add offsets in uintptr_t. Validity of the
    chosen range makes those modular additions exact. -/
namespace Vive.C.Views
open Core.ByteRanges

structure Grouped where
  slot : Nat
  edit : Bool
  count : Nat
  deriving Repr, DecidableEq

namespace Grouped
variable (g : Grouped) (a : Addresses)

def view := Region.view g.slot g.edit

def regions := g.view :: (List.range g.count).map Region.result

def proper (rs : List Region) := rs = g.regions ∧ 0 < g.count ∧ 8*g.count < UInt64.size
instance : Decidable (g.proper rs) := by unfold proper; infer_instance

def index (rev : Bool) (i : Nat) := if rev then g.count - 1 - i else i
def first (rev : Bool) := a.result (g.index rev 0)

def contiguous (rev : Bool) :=
  (List.range (g.count-1)).all fun k =>
    a.result (g.index rev (k+1)) == g.first a rev + (8*(k+1)).toUInt64

def base := if g.contiguous a false then g.first a false else if g.contiguous a true then g.first a true else 0

def block : View := ⟨g.base a,(8*g.count).toUInt64,.write⟩

theorem indexed (rev : Bool) (i : Nat) (inside : i < g.count) : g.index rev i < g.count ∧ g.index rev (g.index rev i) = i := by
  cases rev <;> simp [index] <;> omega

private theorem wordAt {rev : Bool} (chain : g.contiguous a rev) (j : Nat) (inside : j < g.count) :
    a.result (g.index rev j) = g.first a rev + (8*j).toUInt64 := by
  cases j with
  | zero => simp [first]
  | succ k =>
    have hit := List.all_eq_true.mp chain k (List.mem_range.mpr (show k < g.count-1 by omega))
    exact beq_iff_eq.mp hit

private theorem orientation (nonzero : g.base a ≠ 0) :
    ∃ rev, g.contiguous a rev ∧ g.first a rev = g.base a := by
  unfold base at *
  split
  · exact ⟨false,by assumption,rfl⟩
  · split
    · exact ⟨true,by assumption,rfl⟩
    · simp_all

/-- Every result is the word at a distinct position of the selected
    interval, in increasing or decreasing public parameter order. -/
structure Layout (rev : Bool) : Prop where
  width : (g.block a).size.toNat = 8*g.count
  first : 0 < (g.base a).toNat
  bound : (g.base a).toNat + 8*g.count ≤ UInt64.size
  address : ∀ i < g.count, (a.result i).toNat = (g.base a).toNat + 8*g.index rev i

theorem layout (ok : g.proper rs) (valid_ : (g.block a).fits) : ∃ rev, g.Layout a rev := by
  have positive := ok.2.1
  have width : (g.block a).size.toNat = 8*g.count := UInt64.toNat_ofNat_of_lt' ok.2.2
  obtain empty | ⟨nonzero,upper⟩ := valid_
  · simp [empty] at width
    omega
  rw [width] at upper
  change (g.base a).toNat + _ ≤ UInt64.size at upper
  change g.base a ≠ 0 at nonzero
  have first_ : (g.base a).toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using nonzero
  obtain ⟨rev,chain,addr⟩ := orientation g a nonzero
  refine ⟨rev,width,Nat.pos_of_ne_zero first_,upper,?_⟩
  intro i hi
  obtain ⟨fit,refl_⟩ := indexed g rev i hi
  have pointer := wordAt g a chain _ fit
  rw [refl_,addr] at pointer
  have offset : ((8*g.index rev i).toUInt64).toNat = 8*g.index rev i :=
    UInt64.toNat_ofNat_of_lt' (by omega)
  rw [pointer,UInt64.toNat_add,offset,Nat.mod_eq_of_lt]
  change _ < UInt64.size
  omega

end Grouped
end Vive.C.Views
