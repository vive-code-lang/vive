-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.AddressWord.Extent
import Vive.Core.ByteRanges.GuardChecks
import Vive.Memory.Spans

/-! Loan permissions, guard rows and reuse of previously checked host extents. -/
namespace Vive.Core.ByteRanges.AddressWord
open Vive.Memory

/-- Two readers may share a byte. Any pair containing a writer needs disjoint
    spans. This is the permission rule used by Core's memory machine. -/
theorem compatible_iff (hw : 0 < w) (a b : Range w) (ma mb : Mode)
    (oa : a.opens = true) (ob : b.opens = true) :
    (!overlap a b || decide (ma = .read ∧ mb = .read)) = true ↔
      (Loan.mk a.span ma).compatible ⟨b.span, mb⟩ := by
  simp [Loan.compatible, no_overlap_iff hw a b oa ob]

theorem guarded_pair_iff (hw : 0 < w) (a b : Range w) (ma mb : Mode)
    (oa : a.opens = true) (ob : b.opens = true) :
    ((ma == .write || mb == .write) = true → overlap a b = false) ↔
      (Loan.mk a.span ma).compatible ⟨b.span, mb⟩ := by
  rw [no_overlap_iff hw a b oa ob, writer_pair_iff]

/-- Aligned word spans are measured in bytes before any pair check. -/
def wordRange? (base count : BitVec w) (align : Nat) : Option (Range w) :=
  if count.toNat ≤ (2^w - 1) / 8 ∧ (count.toNat = 0 ∨ base.toNat % align = 0)
  then some ⟨base, BitVec.ofNat w (count.toNat * 8)⟩ else none

theorem word_some_iff {base count : BitVec w} {r : Range w} {alignment : Nat} :
    wordRange? base count alignment = some r ↔ count.toNat ≤ (2^w - 1) / 8 ∧
      (count.toNat = 0 ∨ base.toNat % alignment = 0) ∧
      r = ⟨base, BitVec.ofNat w (count.toNat * 8)⟩ := by
  unfold wordRange?
  split <;> simp_all [eq_comm]

theorem word_extent {base count : BitVec w} {r : Range w} {alignment : Nat}
    (h : wordRange? base count alignment = some r) :
    r.base = base ∧ r.bytes.toNat = count.toNat * 8 ∧
      (count.toNat = 0 ∨ base.toNat % alignment = 0) := by
  obtain ⟨countFits, aligned, rfl⟩ := word_some_iff.mp h
  have n := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mp countFits
  have cap : 0 < 2^w := Nat.two_pow_pos _
  exact ⟨rfl, Nat.mod_eq_of_lt (by omega), aligned⟩

/-- A scalar result uses the width's representation of the byte count 8.
    Its mathematical extent is eight bytes under the premise of `wordAt_span`. -/
def wordAt (p : BitVec w) : Range w := ⟨p, 8⟩

theorem wordAt_span (space : 8 < 2^w) (p : BitVec w) :
    (wordAt p).span = ⟨0, p.toNat, 8⟩ := by
  simp [wordAt, Range.span, BitVec.toNat_ofNat, Nat.mod_eq_of_lt space]

/-- The wrapper opens result words and all views, then checks result/result,
    view/result and all view/view pairs selected by the production guard rows. -/
def splitChecks (view : α → Range w) (mode : α → Mode) (args : List α) (outs : List (BitVec w)) :=
  guardChecks Range.opens overlap view mode wordAt args outs

/-- This relates rows of represented descriptors at every positive width.
    Interpreting each result as eight physical bytes also requires `8 < 2^w`.
    At widths 1, 2 and 3 its represented length is zero. -/
theorem splitChecks_iff (hw : 0 < w) (view : α → Range w) (mode : α → Mode)
    (args : List α) (outs : List (BitVec w)) : splitChecks view mode args outs ↔
    (∀ o ∈ outs, (wordAt o).fits) ∧ (∀ a ∈ args, (view a).fits) ∧
      ((outs.map (fun o => (wordAt o).loan .write)) ++ args.map (fun a => (view a).loan (mode a))).Pairwise Loan.compatible := by
  rw [splitChecks, guardChecks_iff Range.span (no_overlap_iff hw)]
  simp only [opens_iff hw, Range.fits, Range.loan]

/-- With no outputs, the guard rows check open extents and pairwise input permissions. -/
theorem rows_iff (hw : 0 < w) (args : List α) (range : α → Range w) (mode : α → Mode) :
    (∀ row ∈ guardRows (fun x => mode x == .write) args,
      (range row.1).opens = true ∧ ∀ b ∈ row.2, overlap (range row.1) (range b) = false) ↔
    (∀ a ∈ args, let r := range a
       r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w)) ∧
      args.Pairwise (fun a b => (Loan.mk (range a).span (mode a)).compatible ⟨(range b).span, mode b⟩) := by
  simpa [splitChecks, guardChecks, guardRows, Range.fits, Range.loan, List.pairwise_map] using
    splitChecks_iff hw range mode args []

/-- A nonempty range reuses a prefix at the same address. An empty view
    needs no address, even when the previous view was nonempty. -/
def Range.coveredBy (r prev : Range w) : Prop :=
  r.bytes = 0 ∨ (r.base = prev.base ∧ r.bytes.toNat ≤ prev.bytes.toNat)

/-- The entry fixes the element size and alignment. A smaller count keeps
    the exact byte product representable and preserves required alignment. -/
theorem counted_covered {prev : Range w} {base : BitVec w} {count saved size alignment : Nat}
    (extent : prev.bytes.toNat = saved * size)
    (aligned : saved = 0 ∨ prev.base.toNat % alignment = 0)
    (hit : count = 0 ∨ (base = prev.base ∧ count ≤ saved)) :
    let r : Range w := ⟨base, BitVec.ofNat w (count * size)⟩
    r.bytes.toNat = count * size ∧ (count = 0 ∨ base.toNat % alignment = 0) ∧ r.coveredBy prev := by
  rcases hit with rfl | ⟨rfl, smaller⟩
  · simp [Range.coveredBy]
  · have bound : count * size ≤ prev.bytes.toNat := extent.symm ▸ Nat.mul_le_mul_right size smaller
    have exactSize : (BitVec.ofNat w (count * size)).toNat = count * size :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound prev.bytes.isLt)
    exact ⟨exactSize, by omega, .inr ⟨rfl, by simpa only [exactSize] using bound⟩⟩

private theorem fits_covered {r prev : Range w} (hit : r.coveredBy prev) (valid : prev.fits) :
    r.fits := by
  rcases hit with empty | ⟨base, size⟩
  · exact .inl empty
  rcases valid with empty | ⟨live, bound⟩
  · left
    apply BitVec.eq_of_toNat_eq
    simpa [empty] using size
  · exact .inr ⟨base ▸ live, by rw [base]; omega⟩

private theorem compatible_covered {a b prevA prevB : Range w} {ma mb : Mode}
    (ha : a.coveredBy prevA) (hb : b.coveredBy prevB)
    (ok : (prevA.loan ma).compatible (prevB.loan mb)) :
    (a.loan ma).compatible (b.loan mb) := by
  rcases ok with separate | readers
  · left
    rcases ha with empty | ⟨baseA, sizeA⟩
    · simp [Range.loan, Range.span, Span.disjoint, empty]
    rcases hb with empty | ⟨baseB, sizeB⟩
    · simp [Range.loan, Range.span, Span.disjoint, empty]
    apply Span.disjoint_subspans separate
    · simp [Range.loan, Range.span, Span.within, baseA, sizeA]
    · simp [Range.loan, Range.span, Span.within, baseB, sizeB]
  · exact .inr readers

/-- Only range checks are reusable. The same formals, modes and result
    pointers preserve every pair selected by the host wrapper. -/
theorem splitChecks_reuse (hw : 0 < w) {prev view : α → Range w} {mode : α → Mode}
    {args : List α} {outs : List (BitVec w)} (checked : splitChecks prev mode args outs)
    (hit : ∀ a ∈ args, (view a).coveredBy (prev a)) :
    splitChecks view mode args outs := by
  rw [splitChecks_iff hw] at checked ⊢
  simp only [List.pairwise_append, List.pairwise_map, List.forall_mem_map] at checked ⊢
  obtain ⟨outFits, inFits, outputs, inputs, cross⟩ := checked
  exact ⟨outFits, fun a ha => fits_covered (hit a ha) (inFits a ha), outputs,
    inputs.imp_of_mem fun ha hb => compatible_covered (hit _ ha) (hit _ hb),
    fun o ho a ha => compatible_covered (.inr ⟨rfl, Nat.le_refl _⟩) (hit a ha) (cross o ho a ha)⟩

end Vive.Core.ByteRanges.AddressWord
