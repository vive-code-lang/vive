-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Scan

/-! A bounded look at the next eight bytes can end partway
    through a scalar. If the input extends farther, return the
    complete prefix and resume validation at that boundary. -/
namespace Vive.Core.Reference.Library.UTF8

def limit (n : Nat) := min n 8
def bounded (n : Nat) (v : Verdict) := if limit n < n ∧ v.error=some 0 then valid v.used else v
def chunk (f : Octets) (n : Nat) := bounded n (scan f (limit n))
@[simp] theorem bounded_ok (n k) : bounded n (valid k) = valid k := by simp [bounded,valid]

variable {f g : Octets} {n k : Nat}
theorem limit_le (n : Nat) : limit n ≤ n := Nat.min_le_left ..
theorem positive (n : Nat) (h : 0<n) : 0<limit n := by unfold limit; omega
theorem bounded_step (n i : Nat) (v : Verdict) : bounded n (advance i v) = advance i (bounded n v) := by
  simp only [bounded,advance]; split <;> rfl

theorem extend_bad (v : Verdict) (p : Exact f k v) (le : k≤n) (e : v.error=some j) (stable : k=n ∨ j≠0) :
    scan f n = v := by
  simp only [Exact,e] at p
  obtain ⟨clean,lt,probe_⟩ := p
  rw [clean.resume (by omega)]
  have no : n-v.used=k-v.used ∨ probe (next f v.used) (k-v.used) ≠ some 0 := by
    cases stable
    · left; omega
    · right; rw [probe_]; simp_all
  have same := probe_extend (g := next f v.used) (show k-v.used≤n-v.used by omega) (fun _ _ => rfl) no
  rw [failed (same.symm.trans probe_) (by omega)]
  cases v; cases e; rfl

def Progress (f : Octets) (n : Nat) (v : Verdict) :=
  match v.error with | none => 0 < v.used ∧ v.used ≤ n ∧ Clean f v.used | some _ => scan f n = v
theorem progress (f : Octets) (pos : 0<n) : Progress f n (chunk f n) := by
  let v := scan f (limit n)
  have exact_ : Exact f (limit n) v := exact_scan ..
  have le := limit_le n
  have cap := positive n pos
  change Progress f n (bounded n v)
  by_cases cut : limit n < n ∧ v.error = some 0
  · rw [bounded,if_pos cut]
    have ⟨t,c⟩ := exact_
    rw [cut.2] at c
    have end_ := short c.2
    have n8 : limit n=8 := by have h := cut.1; unfold limit at *; omega
    exact ⟨by change 0 < v.used; omega,by change v.used≤n; exact Nat.le_trans (consumed exact_) le,t⟩
  rw [bounded,if_neg cut,Progress]
  cases h : v.error
  · have size := exact_.2
    rw [h] at size
    change v.used = limit n at size
    exact ⟨by omega,by omega,exact_.1⟩
  · rename_i j
    apply extend_bad _ exact_ le h
    by_cases long : limit n = n
    · exact .inl long
    · right; intro z; exact cut ⟨by omega,by rw [h,z]⟩

theorem Agree.chunk (a : Agree f g (limit n)) : UTF8.chunk f n = UTF8.chunk g n := congrArg (bounded n) a.scan
theorem Progress.advance (h : Progress f n v) (ok : v.error = none) :
    0 < v.used ∧ v.used ≤ n ∧ scan f n = UTF8.advance v.used (scan (next f v.used) (n-v.used)) := by
  simp only [Progress,ok] at h
  exact ⟨h.1,h.2.1,h.2.2.resume h.2.1⟩
theorem Progress.failed (h : Progress f n v) (no : v.error ≠ none) : scan f n = v := by
  cases e : v.error
  · contradiction
  · simpa [Progress,e] using h

end Vive.Core.Reference.Library.UTF8
