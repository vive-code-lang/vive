-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Failure

/-! The independent validator concatenates scalar encodings.
    Every result consists of a complete prefix and either the
    whole extent or the first malformed or truncated fragment. -/
namespace Vive.Core.Reference.Library.UTF8

inductive Clean : Octets → Nat → Prop where
  | empty (f) : Clean f 0
  | more : Scalar f n → Clean (next f (size f)) (n-size f) → Clean f n

variable {f g : Octets} {n m k : Nat}

theorem Scalar.sized (h : Scalar f n) (le : size f ≤ m) : Scalar f m := ⟨h.begins,le,h.bytes⟩
theorem Scalar.positive (h : Scalar f n) : 0<n := Nat.lt_of_lt_of_le (length f).1 h.fits
theorem Clean.add (h : Scalar f n) (t : Clean (next f (size f)) k) : Clean f (size f+k) :=
  .more (h.sized (by omega)) (by rwa [Nat.add_sub_cancel_left])

structure Verdict where
  used : Nat
  error : Option Nat
  deriving DecidableEq, Repr
def valid (n : Nat) : Verdict := ⟨n,none⟩
def failure (k : Nat) : Verdict := ⟨0,some k⟩
def advance (i : Nat) (v : Verdict) := {v with used := i+v.used}
@[simp] theorem advance_zero (v : Verdict) : advance 0 v = v := by simp [advance]
@[simp] theorem advance_more (i j : Nat) (v : Verdict) : advance i (advance j v) = advance (i+j) v := by simp [advance,Nat.add_assoc]

def scan (f : Octets) (n : Nat) : Verdict :=
  if n=0 then valid 0 else match probe f n with
    | some j => failure j
    | none => advance (size f) (scan (next f (size f)) (n-size f))
termination_by n
decreasing_by have := length f; omega

@[simp] theorem end_ (f : Octets) : scan f 0 = valid 0 := by rw [scan]; simp
theorem failed (h : probe f n = some k) (pos : 0<n) : scan f n = failure k := by rw [scan,if_neg (by omega),h]
theorem resume (h : Scalar f n) : scan f n = advance (size f) (scan (next f (size f)) (n-size f)) := by
  rw [scan,if_neg (Nat.ne_of_gt h.positive),probe_valid.mpr h]

def Exact (f : Octets) (n : Nat) (v : Verdict) :=
  Clean f v.used ∧ match v.error with
    | none => v.used=n
    | some k => v.used<n ∧ probe (next f v.used) (n-v.used)=some k
theorem Exact.extend (h : Exact (next f (size f)) (n-size f) v) (s : Scalar f n) : Exact f n (advance (size f) v) := by
  refine ⟨Clean.add s h.1,?_⟩
  have ok := s.fits
  have rest := h.2
  simp only [advance]
  cases t : v.error
  · rw [t] at rest; change v.used=n-size f at rest
    change size f+v.used = n; omega
  · rw [t] at rest
    obtain ⟨lt,e⟩ := rest
    exact ⟨by omega,by simpa [Nat.sub_sub] using e⟩

theorem exact_scan (f : Octets) (n) : Exact f n (scan f n) := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,end_]; exact ⟨.empty _,rfl⟩
    cases h : probe f n
    · have scalar := probe_valid.mp h
      rw [resume scalar]
      exact (ih _ (by have := length f; omega) _).extend scalar
    · rw [failed h (by omega)]; exact ⟨.empty _,by simp [failure,h,Nat.pos_of_ne_zero z]⟩

theorem consumed (h : Exact f n v) : v.used ≤ n := by
  cases t : v.error <;> simp [Exact,t] at h <;> omega
theorem cause (h : Exact f n v) (e : v.error=some k) : v.used<n ∧ bad (next f v.used) (n-v.used) k ∧ k≤3 := by
  simp only [Exact,e] at h
  obtain ⟨_,lt,code⟩ := h
  have fail := fails (by omega) code
  exact ⟨lt,fail,bad_bound fail⟩

theorem Clean.resume (p : Clean f k) (le : k≤n) : scan f n = advance k (scan (next f k) (n-k)) := by
  induction p generalizing n with
  | empty => simp
  | @more f k s rest ih =>
    rw [UTF8.resume (s.extent le),ih (Nat.sub_le_sub_right le _),next_more,advance_more,Nat.add_sub_of_le s.fits]
    have fit := s.fits
    rw [show n-size f-(k-size f)=n-k by omega]

theorem Clean.valid (h : Clean f n) : scan f n = UTF8.valid n := by
  rw [h.resume (Nat.le_refl _),Nat.sub_self,end_]; rfl

theorem success : (scan f n).error = none ↔ Clean f n := by
  constructor
  · intro h
    obtain ⟨clean,eq⟩ := exact_scan f n
    rw [h] at eq
    rwa [eq] at clean
  · intro h; rw [h.valid]; rfl

theorem Agree.scan (a : Agree f g n) : UTF8.scan f n = UTF8.scan g n := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    by_cases z : n=0
    · simp [z]
    have nz := Nat.pos_of_ne_zero z
    cases h : UTF8.probe f n
    · rw [resume (probe_valid.mp h),resume (probe_valid.mp (a.probe.symm.trans h)),←a.size nz]
      rw [ih _ (by have := length f; omega) (a.next (UTF8.size f))]
    · rw [failed h nz,failed (a.probe.symm.trans h) nz]

end Vive.Core.Reference.Library.UTF8
