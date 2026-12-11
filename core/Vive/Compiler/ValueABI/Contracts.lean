-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Scalar
import Vive.Compiler.Package.WordContract

/-! A package exports scalar bounds as unsigned intervals, wrapping
through zero for signed domains that contain both signs. Guards select
the payload of one or more enclosing variants. -/

namespace Vive.Compiler.ValueABI.Contracts
open Package (WordContract)

abbrev Guards := List (Nat × Nat)
abbrev Reader := Array (Option UInt64)

def active (w : Words) (gs : Guards) := ∀ g ∈ gs, w g.1 = g.2.toUInt64

def holds (w : Words) (r : WordContract) :=
  active w r.guards → r.contains (w r.slot).toNat (w r.slot).toNat

def satisfy (w : Words) (rs : List WordContract) := ∀ r ∈ rs, holds w r

def interval (edge : String) (gs : Guards) (i : Nat) (d : Domain) : WordContract :=
  ⟨edge,i,(d.lower % 2^64).toNat,(d.upper % 2^64).toNat,d.lower < 0 && 0 ≤ d.upper,gs⟩

def bound (edge : String) (gs : Guards) (i : Nat) (d : Domain) :=
  if d.lower = 0 ∧ d.upper = 2^64 - 1 then [] else [interval edge gs i d]

theorem interval_iff (h : representable d) (w : UInt64) :
    (interval edge gs i d).contains w.toNat w.toNat ↔ fits d w := by
  have := w.toNat_lt
  unfold representable at h
  unfold fits decode interval WordContract.contains
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split at h <;> split <;> split <;> simp_all <;> omega

@[simp] theorem satisfy_nil : satisfy w [] := by simp [satisfy]
@[simp] theorem satisfy_cons : satisfy w (r::rs) ↔ holds w r ∧ satisfy w rs := by simp [satisfy]
@[simp] theorem satisfy_append : satisfy w (xs++ys) ↔ satisfy w xs ∧ satisfy w ys := by
  simp [satisfy, or_imp, forall_and]

theorem bound_iff (h : representable d) :
    satisfy w (bound edge gs i d) ↔ (active w gs → fits d (w i)) := by
  unfold bound
  split
  · have := (w i).toNat_lt
    rename_i hfull
    simp [fits,decode,hfull.1,hfull.2]; omega
  · simp only [satisfy_cons, satisfy_nil, and_true, holds]
    exact imp_congr_right (fun _ => interval_iff h _)

def guardBounds (n : Nat) (gs : Guards) := ∀ g ∈ gs, g.1 < n ∧ g.2 < 2^64

/-- Bound all indices and constants used by the native C expression.
The asymmetric shorthand tests are correct for non-wrapping ranges. -/
def wellFormed (n : Nat) (r : WordContract) := r.slot < n ∧ guardBounds n r.guards ∧
  r.low < 2^64 ∧ r.high < 2^64 ∧ (r.wraps → r.low ≠ 0 ∧ r.high ≠ 2^64-1)

def within (n : Nat) (rs : List WordContract) := ∀ r ∈ rs, wellFormed n r

@[simp] theorem within_nil : within n [] := by simp [within]
@[simp] theorem within_cons : within n (r::rs) ↔ wellFormed n r ∧ within n rs := by simp [within]
@[simp] theorem within_append : within n (xs++ys) ↔ within n xs ∧ within n ys := by
  simp [within, or_imp, forall_and]

theorem bound_ok (h : representable d) (iOK : i < n) (guards : guardBounds n gs) :
    within n (bound edge gs i d) := by
  unfold bound
  split
  · exact within_nil
  · simp only [within_cons,within_nil,and_true,wellFormed,interval,iOK,guards,true_and,Bool.and_eq_true,decide_eq_true_eq]
    unfold representable at h
    split at h <;> omega

theorem active_more (ord : tag < 2^64) :
    active w (gs ++ [(i,tag)]) ↔ active w gs ∧ (w i).toNat = tag := by
  simp only [active,List.mem_append, or_imp,forall_and,List.mem_singleton,forall_eq]
  rw [← UInt64.toNat_inj,UInt64.toNat_ofNat',Nat.mod_eq_of_lt ord]

theorem guardBounds_more (h : guardBounds n gs) (index : i < n) (tag : j < 2^64) :
    guardBounds n (gs ++ [(i,j)]) := by
  intro g hit
  rcases List.mem_append.mp hit with old | last
  · exact h g old
  · cases List.mem_singleton.mp last
    exact ⟨index,tag⟩

def supplied (w : Words) (a : Reader) (n : Nat) := ∀ i < n, a[i]?.join = some (w i)

/-- Read all selected slots of the actual argument array. -/
theorem accepts_iff (r : WordContract) (ok : wellFormed n r) (input : supplied w a n) :
    r.accepts a ↔ holds w r := by
  obtain ⟨edge,i,lo,hi,wrap,gs⟩ := r
  obtain ⟨live,guarded,limits⟩ := ok
  have present := input i live
  clear live limits
  simp only [Option.join] at present
  unfold WordContract.accepts holds active
  induction gs with
  | nil => simp [present,Id.run]
  | cons g tail ih =>
    rcases g with ⟨j,tag⟩
    have read := input j (guarded (j,tag) (by simp)).1
    simp only [Option.join] at read
    by_cases selected : w j = UInt64.ofNat tag
    · specialize ih (fun x hx => guarded x (List.mem_cons_of_mem _ hx))
      simpa [present,read,selected, WordContract.contains] using ih
    · simp [present,read,selected,Id.run]

theorem accepted_iff (valid : within n rs) (input : supplied w a n) :
    rs.any (fun r => !(r.accepts a)) = false ↔ satisfy w rs := by
  rw [List.any_eq_false]
  simp
  exact forall_congr' fun r => imp_congr_right fun hit => accepts_iff r (valid r hit) input

end Vive.Compiler.ValueABI.Contracts
