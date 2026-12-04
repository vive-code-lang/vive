-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Bits

/-! The complete request includes the payload, saved pointer, and
worst-case padding. Overflow is tested before the allocator runs. -/
namespace Vive.C.Resources.Aligned

def overhead (a : UInt64) := 8+a.toNat-1

def size (maxAlign bytes a : UInt64) :=
  if a ≤ maxAlign then bytes.toNat else bytes.toNat+overhead a

def padded (a : UInt64) := place 8 (a-1) 8

def locate (maxAlign a : UInt64) (base : Address) :=
  if a ≤ maxAlign then simple base else padded a base

def plan (maxAlign bytes a : UInt64) (alloc : Allocator) :=
  let n := size maxAlign bytes a
  if n < 2^64 then issue alloc n.toUInt64 (locate maxAlign a) else ⟨none,none⟩

private theorem extra (ok : Alignment a) : (8+a-1).toNat = overhead a := by
  have := ok.small
  simp only [UInt64.toNat_sub,UInt64.toNat_add,overhead]
  change (2^64-1+(8+a.toNat)%2^64)%2^64 = _
  omega

theorem allocation (ok : Alignment a) :
    expected.allocate.run maxAlign bytes a alloc = plan maxAlign bytes a alloc := by
  have fits := UInt64.toNat_lt bytes
  have range_ := ok.small
  have bound : (bytes > 18446744073709551615-(8+a-1)) ↔ ¬bytes.toNat + overhead a < 2^64 := by
    have upper : (18446744073709551615 : UInt64).toNat = 2^64-1 := by decide
    have below : (8+a-1) ≤ 18446744073709551615 := by
      rw [UInt64.le_iff_toNat_le,upper]
      have := UInt64.toNat_lt (8+a-1)
      omega
    change (18446744073709551615-(8+a-1)) < bytes ↔ _
    rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ below,upper,extra ok]
    unfold overhead
    omega
  have count : bytes+(8+a-1) = (bytes.toNat+overhead a).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,extra ok]
    rfl
  simp only [expected,Allocate.run,Field.read,plan,size,bound,count]
  by_cases small : a ≤ maxAlign
  · have pick : locate maxAlign a = simple := by funext p; simp [locate,small]
    simp [small,pick,show bytes.toNat < 18446744073709551616 from fits]
  · have pick : locate maxAlign a = padded a := by funext p; simp [locate,small]
    simp only [small,↓reduceIte,pick,padded]
    by_cases fits_ : bytes.toNat + overhead a < 2^64 <;> simp only [fits_,↓reduceIte,not_true_eq_false,not_false_eq_true]

theorem granted (hit : (plan maxAlign bytes a alloc).result = some b) :
    size maxAlign bytes a < 2^64 ∧ ∃ base, alloc (size maxAlign bytes a).toUInt64 = some base ∧
      b = locate maxAlign a base := by
  simp only [plan] at hit
  split at hit <;> try contradiction
  obtain ⟨base,answer,e⟩ := Option.map_eq_some'.mp hit
  exact ⟨by assumption,base,answer,e.symm⟩

theorem requested (asked : (plan maxAlign bytes a alloc).request = some n) : n.toNat = size maxAlign bytes a := by
  simp only [plan] at asked
  split at asked <;> try contradiction
  cases Option.some.inj asked
  exact Nat.mod_eq_of_lt (by assumption)

theorem placement (ok : Alignment a) (space : base.toNat + overhead a < 2^64) :
    let b := padded a base
    base.toNat+8 ≤ b.data.toNat ∧ b.data.toNat ≤ base.toNat+overhead a ∧ b.data.toNat % a.toNat = 0 ∧
    ∃ slot, b.save = some ⟨slot,base⟩ ∧ slot.toNat+8 = b.data.toNat := by
  let x := base+8
  have positive := ok.positive
  have limit := space
  unfold overhead at limit
  have start : x.toNat = base.toNat+8 := by
    unfold x
    rw [UInt64.toNat_add]
    change (base.toNat+8)%2^64 = _
    omega
  obtain ⟨within,aligned⟩ := alignment ok x
  let b := padded a base
  have value : b.data.toNat = x.toNat+(padding x a).toNat := by
    change (x+padding x a).toNat = _
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have lower : base.toNat+8 ≤ b.data.toNat := by omega
  have upper : b.data.toNat ≤ base.toNat+overhead a := by unfold overhead; omega
  have boundary : b.data.toNat % a.toNat = 0 := by rw [value]; exact aligned
  refine ⟨lower,upper,boundary,b.data-8,rfl,?_⟩
  change (b.data-8).toNat+8 = b.data.toNat
  have bound : (8:UInt64) ≤ b.data := UInt64.le_iff_toNat_le.mpr (show 8 ≤ b.data.toNat by omega)
  rw [UInt64.toNat_sub_of_le _ _ bound]
  change b.data.toNat-8+8 = b.data.toNat
  omega

end Vive.C.Resources.Aligned
