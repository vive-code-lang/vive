-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Core.Initialization

/-- Definitely written word offsets. A consecutive run costs one counter,
    independent of allocation size. Out-of-order writes use the sparse set. -/
structure Written where
  contiguous : Nat := 0
  other : Std.HashSet Nat := {}
  deriving Inhabited

namespace Written

def contains (s : Written) (i : Nat) := i < s.contiguous || s.other.contains i

def size (s : Written) := s.contiguous + s.other.size

/-- Extend the prefix by removing its successive new members from the
    sparse set. Each recursive step consumes one member. -/
def extend (i : Nat) (other : Std.HashSet Nat) : Written :=
  if h : i ∈ other then extend (i+1) (other.erase i) else ⟨i,other⟩
termination_by other.size
decreasing_by
  have live := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨i,h⟩
  rw [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at live
  rw [Std.HashSet.size_erase,if_pos h]
  omega

def write (s : Written) (i : Nat) : Written :=
  if i < s.contiguous then s
  else if i > s.contiguous then {s with other := s.other.insert i}
  else extend (i+1) s.other

def meet (a b : Written) : Written :=
  let (short,long) := if a.contiguous ≤ b.contiguous then (a,b) else (b,a)
  {short with other := short.other.filter long.contains}

end Written

end Vive.Core.Initialization
