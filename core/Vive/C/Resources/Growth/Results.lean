-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Parser

namespace Vive.C.Resources.Growth
/-- Interpret the size test in mathematical bytes, before any
    pointer can leave the old buffer. -/
def plan (alloc : Reallocator) (s : Storage) (n width : UInt64) : Answer :=
  if n.toNat ≤ s.capacity then ⟨some s,none⟩
  else if n.toNat*width.toNat < 2^64 then call alloc s (n*width) n
  else ⟨none,none⟩

private theorem possible (n w : UInt64) (nz : w.toNat > 0) :
    n ≤ (18446744073709551615 : UInt64) / w ↔ n.toNat*w.toNat < 2^64 := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,Nat.le_div_iff_mul_le nz]
  change _ ≤ 18446744073709551615 ↔ _
  omega

theorem executes (s : Storage) (bound : s.capacity < 2^64) (nz : w.toNat > 0) :
    expected.reserve.eval alloc s n w = some (plan alloc s n w) := by
  have cap : n ≤ s.capacity.toUInt64 ↔ n.toNat ≤ s.capacity := by
    simp [UInt64.le_iff_toNat_le,show s.capacity.toUInt64.toNat = s.capacity from Nat.mod_eq_of_lt bound]
  have width : w ≠ 0 := by intro h; simp [h] at nz
  have oversize : n > (18446744073709551615 : UInt64) / w ↔ ¬n.toNat*w.toNat < 2^64 := by
    rw [←possible n w nz,UInt64.not_le]
  simp only [expected,Reserve.eval,Variable.read,cap,plan,width,↓reduceIte,oversize]
  by_cases reach : n.toNat*w.toNat < 2^64 <;> by_cases has : n.toNat ≤ s.capacity <;>
    simp only [reach,has,not_true_eq_false,not_false_eq_true,↓reduceIte]

theorem reserves (valid : checked header) (cap : s.capacity < 2^64) (size : 0 < w.toNat) :
    reserve header alloc s n w = some (plan alloc s n w) := by
  have hit : parse header = some expected := eq_of_beq valid
  simp [reserve,hit,executes s cap size]

theorem initializes (valid : checked header) (size : 0 < w.toNat) :
    init header alloc n w = some (plan alloc vacant n w) := by
  have hit : parse header = some expected := eq_of_beq valid
  rw [init,hit]
  exact executes _ (by decide) size

/-- The trace contains one observed allocation exactly when the
    new extent is larger and its byte count is representable. -/
theorem requested (e : (plan alloc prev n width).request = some req) :
    prev.capacity < n.toNat ∧ req.before = prev.pointer ∧ req.bytes.toNat = n.toNat*width.toNat ∧
      req.result = alloc prev.pointer req.bytes := by
  unfold plan at e
  split at e <;> try contradiction
  rename_i larger
  split at e <;> try contradiction
  rename_i fits
  cases Option.some.inj e
  exact ⟨by omega,rfl,by simp [UInt64.toNat_mul,Nat.mod_eq_of_lt fits],rfl⟩

theorem asks (prev : Storage) (n w : UInt64) :
    (plan alloc prev n w).request.isSome ↔ prev.capacity < n.toNat ∧ n.toNat*w.toNat < 2^64 := by
  unfold plan; split
  · simp_all; omega
  · split <;> simp_all [call]

theorem published (hit : (plan alloc prev n width).published = some dst) :
    dst = prev ∧ n.toNat ≤ prev.capacity ∨
      ∃ ptr, alloc prev.pointer (n*width) = some ptr ∧ prev.capacity < n.toNat ∧
        dst = {prev with pointer := some ptr, capacity := n.toNat} := by
  unfold plan at hit
  split at hit
  · exact .inl ⟨(Option.some.inj hit).symm,by assumption⟩
  split at hit <;> try contradiction
  obtain ⟨ptr,got,eq⟩ := Option.map_eq_some'.mp hit
  exact .inr ⟨ptr,got,by omega,eq.symm⟩

def delivered (alloc : Reallocator) (n w : UInt64) :=
  if n.toNat = 0 then none else alloc none (n*w)

theorem created (got : (plan alloc vacant n width).published = some dst) :
    dst = ⟨delivered alloc n width,n.toNat,0,.buffer⟩ := by
  rcases published got with ⟨rfl,z⟩ | ⟨ptr,call_,nz,rfl⟩
  · have h : n.toNat = 0 := Nat.eq_zero_of_le_zero z
    simp [vacant,delivered,h]
  · have h : n.toNat ≠ 0 := by omega
    change alloc none _ = _ at call_
    simp [vacant,delivered,h,call_]

theorem outcome (alloc : Reallocator) (n w : UInt64) :
    (plan alloc vacant n w).published.isSome ↔
      n.toNat = 0 ∨ n.toNat*w.toNat < 2^64 ∧ (alloc none (n*w)).isSome := by
  unfold plan; split
  · simp_all [vacant]
  · split <;> simp_all [vacant,call]; omega

end Vive.C.Resources.Growth
