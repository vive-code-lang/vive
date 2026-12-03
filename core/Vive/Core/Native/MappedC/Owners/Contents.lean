-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Model

/-! A known initializer in an overwritten allocation is established
by an actual indexed write. A zeroed allocation has every word
initialized when published. -/
namespace Vive.Core.Native.MappedC.Owners

open Vive.C.Mapped.Owners (Data Flavor)

structure Contents where
  count : Nat
  all : Bool
  filled : List Nat
  deriving Repr, DecidableEq, Inhabited

def Contents.new (flavor : Flavor) (n : Nat) : Contents := ⟨n,flavor == .zeroed,[]⟩
def Contents.store (p : Contents) (i : Nat) : Contents := {p with filled := (i :: p.filled).mergeSort (· ≤ ·)}
def Contents.knows (p : Contents) (i : Nat) := p.all || p.filled.contains i

def Contents.complete (p : Contents) :=
  p.all || (p.count ≤ p.filled.length && (List.range p.count).all p.knows)

theorem Contents.known {p : Contents} (ok : p.complete) (inside : i < p.count) : p.knows i := by
  rcases Bool.or_eq_true_iff.mp ok with all | found
  · simp [knows,all]
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp found).2 i (List.mem_range.mpr inside)

structure Contents.Supplied (p : Contents) (data : Data) (words : Array UInt64) : Prop where
  physical : data.size = p.count
  logical : words.size = p.count
  reads : ∀ i, p.knows i → data[i]? = words[i]?.map some

end Vive.Core.Native.MappedC.Owners
