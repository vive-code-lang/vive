-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Arguments

namespace Vive.C.Objects.Public
open Machine (Bases)
open Views (Helpers)

def safe (ps : List Shape) (args : Arguments) (base : Bases) (i : Nat) :=
  amount ps args i < 2^64 ∧ (args[i]!.count = 0 ∨ (address args base i).toNat % (param ps i).align = 0)

/-- The first test in a typed view guard is the division by the size
    of one element, before the byte length is computed in size_t. -/
def checked (ps : List Shape) (args : Arguments) (base : Bases) (i : Nat) :=
  decide (args[i]!.count.toNat ≤ (2^64-1) / (param ps i).stride ∧
    (args[i]!.count = 0 ∨ (address args base i).toNat % (param ps i).align = 0))

def eligible (ps : List Shape) (i : Nat) :=
  (param ps i).input && (param ps i).stride > 0 && (param ps i).align > 0

/-- A scalar wrapper with a single result pointer publishes to that
    pointer under the caller's writable-storage contract. A signature
    carrying a span checks all input and output ranges together. -/
def intervals (ps : List Shape) :=
  if (regions ps).length = 1 ∧ (positions ps Shape.input).isEmpty then [] else regions ps

theorem pair {ps : List Shape} {a b : Views.Region} (left : a ∈ regions ps) (right : b ∈ regions ps)
    (different : a ≠ b) : intervals ps = regions ps := by
  unfold intervals
  split
  · rename_i h
    obtain ⟨item,eq⟩ := List.length_eq_one_iff.mp h.1
    rw [eq] at left right
    exact (different ((List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm)).elim
  · rfl

def Covers (w : Wrapper) :=
  (∀ i ∈ w.geometry, eligible w.parameters i) ∧
  (∀ i ∈ positions w.parameters Shape.checked, i ∈ w.geometry) ∧
  Views.Covers (intervals w.parameters) w.tests

instance : Decidable (Covers w) := by unfold Covers; infer_instance

def preflight (w : Wrapper) (args : Arguments) (base : Bases) (h := Helpers.specified) :=
  w.geometry.all (checked w.parameters args base) && Views.passed (addresses w.parameters args base) w.tests h

def Admitted (ps : List Shape) (args : Arguments) (base : Bases) :=
  (∀ i, (param ps i).input → safe ps args base i) ∧ Views.Admitted (addresses ps args base) (intervals ps)

private theorem division {n k : Nat} (h : 0 < k) : n ≤ (2^64-1) / k ↔ n*k < 2^64 := by
  rw [Nat.le_div_iff_mul_le h]
  omega

theorem checked_iff (decl : eligible ps i) : checked ps args base i ↔ safe ps args base i := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at decl
  simp [checked,safe,amount,division decl.1.2]

private theorem selected (h : (param ps i).checked) : i ∈ positions ps Shape.checked := by
  cases found : ps[i]? with
  | none => simp [param,found,Shape.checked] at h
  | some ty =>
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa [positions,found,param,this] using h

private theorem byte (view : (param ps i).input) (trivial_ : (param ps i).checked = false) :
    safe ps args base i := by
  unfold safe amount
  generalize param ps i = t at *
  cases t <;> try contradiction
  simp only [Shape.checked,Bool.or_eq_false_iff,bne_eq_false_iff_eq] at trivial_
  simp [Shape.stride,Shape.align,trivial_.1,trivial_.2,Nat.mod_one]
  exact UInt64.toNat_lt _

/-- Exactly the declared admissibility policy. Width scaling never
    truncates on admission. An empty view needs no element alignment.
    The interval policy permits aliases among read-only ranges. -/
theorem Covers.admits (cert : Covers w) (rt : Views.Helpers.Linked helpers) :
    preflight w args base helpers ↔ Admitted w.parameters args base := by
  obtain ⟨tested,required,intervals⟩ := cert
  rw [preflight,Admitted,Bool.and_eq_true,intervals.linked rt,List.all_eq_true]
  constructor
  · rintro ⟨tests,rest⟩
    refine ⟨?_,rest⟩
    intro i input
    cases h : (param w.parameters i).checked with
    | false => exact byte input h
    | true =>
      have member := required i (selected h)
      exact (checked_iff (tested i member)).mp (tests i member)
  · rintro ⟨layout,rest⟩
    refine ⟨?_,rest⟩
    intro i member
    have ok := tested i member
    apply (checked_iff ok).mpr
    apply layout
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

end Vive.C.Objects.Public
