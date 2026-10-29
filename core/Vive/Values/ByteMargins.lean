import Init

/-! A finite map of lower bounds indexed by word slot. Byte-offset analysis
    uses the same lattice for a word's value and its distance from a view end. -/
namespace Vive.Values.FixedBytes

abbrev Margins := List (Nat × Nat)

namespace Margins

def write (facts : Margins) (i k : Nat) : Margins :=
  (i,k) :: facts.filter (·.1 != i)

/-- The weaker bound survives when both incoming edges establish one. -/
def intersect (a b : Margins) : Margins :=
  a.filterMap fun (i,k) => (b.lookup i).map fun m => (i,min k m)

def Valid (facts : Margins) (P : Nat → Nat → Prop) := ∀ i k, (i,k) ∈ facts → P i k

theorem lookup_valid (known : Valid facts P) (found : facts.lookup i = some k) : P i k := by
  obtain ⟨left,right,rfl,_⟩ := List.lookup_eq_some_iff.mp found
  exact known i k (by simp)

theorem write_valid (known : Valid facts P) (value : P i k) : Valid (write facts i k) P := by
  intro j m member
  rcases List.mem_cons.mp member with h | h
  · cases h; exact value
  · exact known j m (List.mem_filter.mp h).1

theorem intersect_right (known : Valid b P) (weaken : ∀ i k m, k ≤ m → P i m → P i k) :
    Valid (intersect a b) P := by
  intro j m member
  obtain ⟨⟨i,k⟩,_,result⟩ := List.mem_filterMap.mp member
  obtain ⟨n,found,eq⟩ := Option.map_eq_some'.mp result
  cases eq
  exact weaken _ _ n (Nat.min_le_right ..) (lookup_valid known found)

end Margins
end Vive.Values.FixedBytes
