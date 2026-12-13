-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import ViveProofs.Text.Signed

/-!
The fixed-integer part of VC-001 chooses a representation for an inclusive interval.
`RangeAdmission` specifies this choice after the type arguments have been split
into strings. Each endpoint has a signed decimal spelling with at least one digit.
-/

namespace ViveProofs.Arithmetic
open Vive.Core

/-- Both endpoints belong to the selected representation, in ascending order. -/
def Representable (d : IntDomain) : Prop :=
  d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

/-- Width is minimal among *all* representations containing the interval.
    The inferred representation is signed exactly when the lower bound is negative. -/
def Narrowest (d : IntDomain) : Prop :=
  d.rep.signed = decide (d.lo < 0) ∧
  ∀ other : IntRep, other.lower ≤ d.lo → d.hi ≤ other.upper → d.rep.bits ≤ other.bits

/-- An explicit third argument selects storage by its fixed integer name.
    With two arguments the choice obeys `Narrowest`. -/
def RangeAdmission (args : List String) (d : IntDomain) : Prop :=
  match args with
  | a :: b :: rest =>
    Text.Signed a d.lo ∧ Text.Signed b d.hi ∧ Representable d ∧
    match rest with
    | [] => Narrowest d
    | [name] => name = d.rep.spelling
    | _ => False
  | _ => False

theorem intRep_name_iff (name : String) (r : IntRep) :
    IntRep.ofName? name = some r ↔ name = r.spelling := by
  constructor
  · unfold IntRep.ofName? IntRep.byName?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases r with | mk signed width => cases signed <;> cases width <;> rfl

private def candidates (signed : Bool) : List IntRep :=
  [.u8, .u16, .u32, .u64].map (IntRep.mk signed)

private theorem candidate_iff (signed : Bool) (r : IntRep) :
    r ∈ candidates signed ↔ r.signed = signed := by
  cases r with
  | mk s w => cases w <;> simp [candidates, eq_comm]

private theorem candidates_sorted (signed : Bool) :
    (candidates signed).Pairwise (fun a b => a.bits < b.bits) := by
  cases signed <;> decide

private theorem find_least (xs : List IntRep) (fits : IntRep → Bool)
    (sorted : xs.Pairwise (fun a b => a.bits < b.bits)) (rep : IntRep) :
    xs.find? fits = some rep ↔
      rep ∈ xs ∧ fits rep ∧ ∀ r ∈ xs, fits r → rep.bits ≤ r.bits := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨smaller, ordered⟩ := List.pairwise_cons.mp sorted
    by_cases h : fits head <;> simp [h, ih ordered]
    · constructor
      · rintro rfl
        exact ⟨Or.inl rfl, h, Nat.le_refl _, fun r mem _ => Nat.le_of_lt (smaller r mem)⟩
      · rintro ⟨(rfl | mem), _, le, _⟩
        · rfl
        · exact False.elim (Nat.not_le_of_gt (smaller rep mem) le)
    · rintro fit _ rfl
      contradiction

/-- Any containing representation yields a candidate at the same width.
    For nonnegative intervals one may switch from signed to unsigned. -/
private theorem candidate_fits (r : IntRep) (lower : r.lower ≤ lo) (upper : hi ≤ r.upper) :
    let s := IntRep.mk (lo < 0) r.width
    s.lower ≤ lo ∧ hi ≤ s.upper := by
  cases r with
  | mk signed width =>
    by_cases neg : lo < 0 <;> cases signed <;> cases width <;>
      simp [neg, IntRep.lower, IntRep.upper, IntRep.bits, IR.WordWidth.bits] at lower upper ⊢ <;> omega

private theorem inferred_iff (rep : IntRep) (lo hi : Int) :
    (candidates (lo < 0)).find? (fun r => r.lower ≤ lo && hi ≤ r.upper) = some rep ↔
      (rep.lower ≤ lo ∧ hi ≤ rep.upper) ∧ Narrowest ⟨rep, lo, hi⟩ := by
  rw [find_least _ _ (candidates_sorted _)]
  simp only [candidate_iff, Bool.and_eq_true, decide_eq_true_eq, Narrowest]
  constructor
  · rintro ⟨sign, fits, least⟩
    exact ⟨fits, sign, fun other low high =>
      least ⟨lo < 0, other.width⟩ rfl (candidate_fits other low high)⟩
  · rintro ⟨fits, sign, least⟩
    exact ⟨sign, fits, fun r _ fit => least r fit.1 fit.2⟩

private theorem selection (s : Option IntRep) (lo hi : Int) (d : IntDomain) (error : String) :
    (match s with | some rep => .ok ⟨rep, lo, hi⟩ | _ => throw error : Result IntDomain) = .ok d ↔
      lo = d.lo ∧ hi = d.hi ∧ s = some d.rep := by
  cases s <;> cases d <;> simp [and_comm, and_left_comm, and_assoc, throw]

/-- Exact admission, including malformed argument lists, empty and oversized intervals,
    and the storage identity returned for each admitted range. -/
theorem parseRange_iff (args : List String) (d : IntDomain) :
    IntDomain.parseRange args = .ok d ↔ RangeAdmission args d := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [IntDomain.parseRange, RangeAdmission, throw]
  · simp [IntDomain.parseRange, RangeAdmission, throw]
  simp only [RangeAdmission,←Text.decimalInt_iff]
  cases hl : decimalInt? a with
  | none => simp [IntDomain.parseRange, RangeAdmission, throw, hl]
  | some lo =>
    cases hh : decimalInt? b with
    | none => simp [IntDomain.parseRange, RangeAdmission, throw, hl, hh]
    | some hi =>
      by_cases empty : hi < lo
      · simp [IntDomain.parseRange, RangeAdmission, hl, hh, empty, Representable,
          bind, Except.bind, throw]
        rintro rfl rfl
        omega
      have ordered : lo ≤ hi := by omega
      rcases rest with _ | ⟨name, _ | ⟨x, xs⟩⟩ <;>
        simp [IntDomain.parseRange, RangeAdmission, hl, hh, empty, Representable,
          bind, Except.bind, pure, Except.pure]
      · refine (selection ((candidates (lo < 0)).find? (fun r => r.lower ≤ lo && hi ≤ r.upper)) lo hi d _).trans ?_
        simp [inferred_iff]
        rintro rfl rfl
        simp [ordered]
      · rw [← intRep_name_iff]
        cases IntRep.ofName? name with
        | none => simp
        | some rep =>
          simp
          refine (selection (if rep.lower ≤ lo ∧ hi ≤ rep.upper then some rep else none) lo hi d _).trans ?_
          simp
          rintro rfl rfl rfl
          simp [ordered]

theorem parseRange_representable (ok : IntDomain.parseRange args = .ok d) : Representable d := by
  have admitted := (parseRange_iff args d).mp ok
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · contradiction
  · contradiction
  · exact admitted.2.2.1

/-- Inference succeeds whenever the interval fits *any* representation, even
    if that witness has a different signedness from the selected one. -/
theorem parseRange_inferred_iff (a b : String) :
    (∃ d, IntDomain.parseRange [a, b] = .ok d) ↔
      ∃ d, Text.Signed a d.lo ∧ Text.Signed b d.hi ∧ Representable d := by
  simp only [parseRange_iff, RangeAdmission]
  constructor
  · rintro ⟨d, low, high, fits, _⟩
    exact ⟨d, low, high, fits⟩
  · rintro ⟨⟨r, lo, hi⟩, low, high, lower, ordered, upper⟩
    have found : ((candidates (lo < 0)).find? (fun s => s.lower ≤ lo && hi ≤ s.upper)).isSome := by
      apply List.find?_isSome.mpr
      refine ⟨⟨lo < 0, r.width⟩, (candidate_iff _ _).mpr rfl, ?_⟩
      simpa using candidate_fits r lower upper
    obtain ⟨rep, selected⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨⟨l, h⟩, least⟩ := (inferred_iff rep lo hi).mp selected
    exact ⟨⟨rep, lo, hi⟩, low, high, ⟨l, ordered, h⟩, least⟩

end ViveProofs.Arithmetic
