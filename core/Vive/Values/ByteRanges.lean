import Vive.Memory

/-! Borrowed buffers at the 64-bit C boundary. The host supplies live storage
    for each nonempty view and an aligned writable result word. Address arithmetic
    establishes which supplied views may coexist during the synchronous call. -/
namespace Vive.Values.ByteRanges

open Vive.Memory

/-- Host byte addresses share a flat address space. Lengths count bytes. -/
structure View where
  base : UInt64
  size : UInt64
  mode : Mode

def View.loan (v : View) : Loan := ⟨⟨0, v.base.toNat, v.size.toNat⟩, v.mode⟩

/-- The last byte of a nonempty range must have a representable address. -/
def valid (v : View) : Bool :=
  v.size == 0 || (v.base != 0 && decide (v.size - 1 ≤ 0xffffffffffffffff - v.base))

def View.fits (v : View) : Prop :=
  v.size = 0 ∨ (v.base ≠ 0 ∧ v.base.toNat + v.size.toNat ≤ UInt64.size)

theorem valid_iff (v : View) : valid v = true ↔ v.fits := by
  by_cases empty : v.size = 0
  · simp [valid, View.fits, empty]
  have positive : v.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using empty
  have one : 1 ≤ v.size := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have limit := v.base.toNat_lt
  have top : v.base ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by simp [UInt64.size] at *; omega)
  simp [valid, View.fits, empty, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ one,
    UInt64.toNat_sub_of_le _ _ top, UInt64.size]
  omega

/-- Compare the distance between starts without forming either one-past address. -/
def overlap (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false
  else if a.base ≤ b.base then decide (b.base - a.base < a.size)
  else decide (a.base - b.base < b.size)

theorem no_overlap_iff (a b : View) :
    overlap a b = false ↔ a.loan.span.disjoint b.loan.span := by
  by_cases ha : a.size = 0
  · simp [overlap, ha, View.loan, Span.disjoint]
  by_cases hb : b.size = 0
  · simp [overlap, hb, View.loan, Span.disjoint]
  have ha' : a.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using ha
  have hb' : b.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hb
  by_cases order : a.base ≤ b.base
  · have le := UInt64.le_iff_toNat_le.mp order
    simp [overlap, ha, hb, order, View.loan, Span.disjoint, UInt64.lt_iff_toNat_lt,
          UInt64.toNat_sub_of_le _ _ order]
    omega
  · have lt : b.base.toNat < a.base.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr order
      omega
    have back : b.base ≤ a.base := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [overlap, ha, hb, order, View.loan, Span.disjoint, UInt64.lt_iff_toNat_lt,
          UInt64.toNat_sub_of_le _ _ back]
    omega

def compatible (a b : View) : Bool :=
  (a.mode == .read && b.mode == .read) || !overlap a b

theorem compatible_iff (a b : View) :
    compatible a b = true ↔ a.loan.compatible b.loan := by
  simp [compatible, no_overlap_iff, Loan.compatible, View.loan, or_comm]

/-- Check every unordered pair, including two occurrences of the same argument. -/
def admit : List View → Bool
  | [] => true
  | v :: rest => valid v && rest.all (compatible v) && admit rest

theorem admit_iff (views : List View) :
    admit views = true ↔ (∀ v ∈ views, v.fits) ∧
      views.Pairwise (fun a b => a.loan.compatible b.loan) := by
  induction views with
  | nil => simp [admit]
  | cons v rest ih => simp [admit, ih, valid_iff, compatible_iff, and_assoc, and_left_comm, and_comm]

/-- The exported scalar result occupies eight exclusive bytes. -/
def resultAt (base : UInt64) : View := ⟨base, 8, .write⟩

theorem result_disjoint (ok : admit (resultAt out :: args) = true) (hv : v ∈ args) :
    (resultAt out).loan.span.disjoint v.loan.span := by
  have pair := List.rel_of_pairwise_cons ((admit_iff _).mp ok).2 hv
  exact pair.resolve_right (by simp [resultAt, View.loan])

/-- The existing memory semantics then rules out conflicting accesses between
    distinct admitted arguments, including a write through the result pointer. -/
theorem no_conflict (ok : compatible a b = true) (left : a.loan.covers e)
    (right : b.loan.covers f) : ¬e.races f :=
  compatible_noRace ((compatible_iff a b).mp ok) left right

end Vive.Values.ByteRanges
