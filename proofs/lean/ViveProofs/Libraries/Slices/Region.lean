-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Sequence
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Region

def code : List Instr :=
  [.step (.cmp .le (.reg 1) (.reg 2)) 1 4,
   .step (.bin .sub 4 (.reg 2) (.reg 1)) 2 2,
   .step (.openSlice 3 0 (.reg 1) (.reg 4)) 3 4,
   .ret true,
   .ret false]

def wholeBody : List Instr := [.step (.object (.reborrow 1 0)) 1 1,.ret true]

def args (item : Value) (lo hi : Nat) (out : Option Value) := #[some item,reg lo,reg hi,out]
def bounds (v : View) (lo hi : Nat) := if lo ≤ hi ∧ hi ≤ v.n then some (v.range lo (hi-lo)) else none

/-- Both the vector and sub-slice constructors use the same half-open
    bounds. A zero-length region retains its start and backing array. -/
theorem sub {v : View} (body : Body q code 1) (from_ : v.Origin item) (first : lo < UInt64.size) (stop : hi < UInt64.size) :
    Publishes p pol q m (args item lo hi) (bounds v lo hi) := by
  let s := ((Bank.empty.set 0 (some item)).set 1 (reg lo)).set 2 (reg hi)
  apply Produces.returns
  refine Produces.start body (s := s) (n := 5) ?_ rfl
  refine Resident.testLE (body.site 0) first stop rfl rfl ?_ ?_
  · intro fits
    refine At.bin (body.site 1) (Library.word_sub fits) rfl ?_
    refine projectFrom (body.site 2) first (k := hi-lo) (by omega) from_ rfl rfl rfl ?_ ?_
    · intro upper
      have found : bounds v lo hi = some (v.range lo (hi-lo)) := if_pos ⟨fits,by omega⟩
      rw [found]
      exact At.finish (body.site 3) (args item lo hi _) rfl ⟨rfl,rfl,rfl⟩
    · intro outside
      have no : bounds v lo hi = none := if_neg (by omega)
      rw [no]
      exact At.finish (body.site 4) (args item lo hi none) rfl ⟨rfl,rfl,rfl⟩
  · intro inverted
    have no : bounds v lo hi = none := if_neg (by omega)
    rw [no]
    exact At.finish (body.site 4) (args item lo hi none) rfl ⟨rfl,rfl,rfl⟩

def unbounded (item : Value) (out : Option Value) := #[some item,out]

theorem whole {v : View} (body : Body q wholeBody 0) (from_ : v.Origin item) :
    Publishes p pol q m (unbounded item) v.slot := by
  have eq : item.whole = v.value := by
    cases from_ <;> simp [Value.whole,Value.referent,View.value,View.range,View.array]
  let s := Bank.empty.set 0 (some item)
  apply Produces.returns
  refine Produces.start body (s := s) (n := 2) ?_ rfl
  refine At.advance (after := m) (ok := true) (t := s.set 1 (some item.whole)) (body.site 0) rfl ?_
  rw [eq]
  exact At.finish (body.site 1) (unbounded item v.slot) rfl ⟨rfl,rfl,rfl⟩

end Region

end ViveProofs.Libraries.Slices
