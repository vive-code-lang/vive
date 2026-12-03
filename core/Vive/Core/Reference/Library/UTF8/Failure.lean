-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Scalar

/-! A failure either exhausts a proper prefix of a scalar or
    pinpoints its first invalid byte. A malformed lead and the
    first invalid continuation both report one. -/
namespace Vive.Core.Reference.Library.UTF8

def range (f : Octets) (a b : Nat) := ∀ j, a ≤ j → j<b → validByte f j
def truncated (f : Octets) (n : Nat) := lead (head f) ∧ n < size f ∧ range f 1 n
def malformed (f : Octets) (n k : Nat) :=
  (k=1 ∧ ¬lead (head f)) ∨
  (lead (head f) ∧ 1 ≤ k ∧ k < n ∧ k < size f ∧ range f 1 k ∧ ¬validByte f k)
def bad (f : Octets) (n k : Nat) := if k=0 then truncated f n else malformed f n k

variable {f g : Octets} {n m i k j : Nat}

private theorem empty (f : Octets) (a) : range f a a := by intro j x y; omega
private theorem before (h : validByte f i) (after : range f (i+1) k) : range f i k := by
  intro j lo hi
  by_cases e : j=i
  · rwa [e]
  · exact after _ (by omega) hi

private theorem reason (lo : 1 ≤ i) (le : i ≤ n) (h : inspect f n i k = some j) :
    (j=0 ∧ n<i+k ∧ range f i n) ∨
    (i ≤ j ∧ j<n ∧ j<i+k ∧ range f i j ∧ ¬validByte f j) := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [inspect] at h
    split at h
    · have e : i=n := by omega
      subst i; cases h
      exact .inl ⟨rfl,by omega,empty f _⟩
    · split at h
      · rename_i ok
        rcases ih (by omega) (by omega) h with ⟨z,lt,prior⟩ | ⟨a,b,c,d,no⟩
        · exact .inl ⟨z,by omega,before ok prior⟩
        · exact .inr ⟨by omega,b,by omega,before ok d,no⟩
      · cases h
        exact .inr ⟨Nat.le_refl _,by omega,by omega,empty f _,by assumption⟩

theorem fails (pos : 0<n) (h : probe f n = some j) : bad f n j := by
  rw [probe,if_neg (Nat.ne_of_gt pos)] at h
  by_cases ok : lead (head f)
  · rw [if_pos ok] at h
    have width := length f
    rcases reason (by decide) pos h with ⟨rfl,lt,prior⟩ | ⟨a,b,c,d,no⟩
    · exact ⟨ok,by omega,prior⟩
    · rw [bad,if_neg (by omega)]
      exact .inr ⟨ok,a,b,by omega,d,no⟩
  · rw [if_neg ok] at h; cases h; exact .inl ⟨rfl,ok⟩

theorem bad_bound (h : bad f n k) : k ≤ 3 := by
  have width := length f
  unfold bad at h; split at h
  · omega
  · rcases h with ⟨rfl,_⟩ | ⟨_,_,_,c,_⟩ <;> omega
theorem short (h : probe f n = some 0) : n < 4 := by
  by_cases z : n=0
  · omega
  have t : truncated f n := fails (by omega) h
  have lt := t.2.1; have := length f; omega

def Agree (f g : Octets) (n : Nat) := ∀ i<n, f i=g i
theorem Agree.head (h : Agree f g n) (nz : 0<n) : UTF8.head f = UTF8.head g := congrArg UInt8.toNat (h 0 nz)
theorem Agree.size (h : Agree f g n) (nz : 0<n) : UTF8.size f = UTF8.size g := congrArg width (h.head nz)
theorem Agree.next (h : Agree f g n) (k) : Agree (UTF8.next f k) (UTF8.next g k) (n-k) := fun j lt => h (k+j) (by omega)

private theorem compare (h : Agree f g n) (lt : i<n) : validByte f i = validByte g i := by
  simp only [validByte,h.head (by omega),h _ lt]

private theorem inspect_more (le : n ≤ m) (a : Agree f g n) (h : m=n ∨ inspect f n i k ≠ some 0) :
    inspect f n i k = inspect g m i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [inspect,inspect]
    by_cases end_ : n ≤ i
    · have eq : m=n := h.resolve_right (fun no => no (by simp [inspect,end_]))
      rw [eq,if_pos end_,if_pos end_]
    · rw [if_neg end_,if_neg (show ¬m≤i by omega)]
      have cmp := compare a (Nat.lt_of_not_ge end_)
      by_cases ok : validByte f i
      · rw [if_pos ok,if_pos (cmp.mp ok)]
        apply ih
        simpa [inspect,end_,ok] using h
      · rw [if_neg ok,if_neg (mt cmp.mpr ok)]

theorem probe_extend (le : n ≤ m) (a : Agree f g n) (h : m=n ∨ probe f n ≠ some 0) : probe f n = probe g m := by
  by_cases z : n=0
  · have eq : m=n := h.resolve_right (fun no => no (by simp [probe,z]))
    simp [probe,z,eq]
  have nz := Nat.pos_of_ne_zero z
  have same := a.head nz
  rw [probe,probe,if_neg z,if_neg (show m≠0 by omega),←same]
  by_cases ok : lead (head f)
  · rw [if_pos ok,if_pos ok,←a.size nz]
    exact inspect_more le a (by simpa [probe,z,ok] using h)
  · rw [if_neg ok,if_neg ok]

theorem Agree.probe (h : Agree f g n) : UTF8.probe f n = UTF8.probe g n :=
  probe_extend (Nat.le_refl _) h (.inl rfl)

end Vive.Core.Reference.Library.UTF8
