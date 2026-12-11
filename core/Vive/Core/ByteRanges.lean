-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.AddressWord
import Vive.Core.ByteRanges.Overlap
import Vive.Memory.Events

/-! Borrowed buffers at the 64-bit C boundary. The host supplies live storage
    for each nonempty view and each aligned writable result word. Address arithmetic
    establishes which supplied views may coexist during the synchronous call. -/
namespace Vive.Core.ByteRanges
open Vive.Memory

/-- Convert a host word count into the byte extent used by all overlap checks.
    The C ABI supplies the alignment of uint64_t. An empty view may start anywhere. -/
def wordView? (base count : UInt64) (alignment : Nat) : Option View :=
  if count.toNat ≤ (UInt64.size - 1) / 8 ∧ (count = 0 ∨ base.toNat % alignment = 0) then
    some ⟨base, UInt64.ofNat (count.toNat * 8), .read⟩
  else none

theorem wordView_some_iff :
    wordView? base count alignment = some v ↔
      count.toNat ≤ (UInt64.size - 1) / 8 ∧ (count = 0 ∨ base.toNat % alignment = 0) ∧
      v = ⟨base, UInt64.ofNat (count.toNat * 8), .read⟩ := by
  unfold wordView?
  split <;> simp_all [eq_comm]

theorem wordView_extent (h : wordView? base count alignment = some v) :
    v.base = base ∧ v.size.toNat = count.toNat * 8 ∧ v.mode = .read := by
  obtain ⟨cap, _, rfl⟩ := wordView_some_iff.mp h
  have fits : count.toNat * 8 < UInt64.size := by
    simp [UInt64.size] at cap ⊢
    omega
  exact ⟨rfl, UInt64.toNat_ofNat_of_lt' fits, rfl⟩

/-- Every byte of an in-bounds element lies in the same range as the exported loan. -/
theorem word_byte_covered (h : wordView? base count alignment = some v)
    (ok : valid v = true) (index : Nat) (hi : index < count.toNat) (byte : Nat) (hb : byte < 8) :
    base.toNat + 8 * index + byte < v.base.toNat + v.size.toNat ∧
      v.base.toNat + v.size.toNat ≤ UInt64.size := by
  obtain ⟨rfl, size, _⟩ := wordView_extent h
  rcases (valid_iff v).mp ok with empty | ⟨_, bound⟩
  · simp [empty] at size
    omega
  · omega

theorem result_disjoint (ok : admit (resultAt out :: args) = true) (hv : v ∈ args) :
    (resultAt out).loan.span.disjoint v.loan.span := by
  have pair := List.rel_of_pairwise_cons ((admit_iff _).mp ok).2 hv
  exact pair.resolve_right (by simp [resultAt, View.loan])

/-- The existing memory semantics then rules out conflicting accesses between
    distinct admitted arguments, including a write through the result pointer. -/
theorem no_conflict (ok : compatible a b = true) (left : a.loan.covers e)
    (right : b.loan.covers f) : ¬e.races f :=
  compatible_noRace ((compatible_iff a b).mp ok) left right

/-- Checks emitted for result/result, input/result and writer/input pairs. -/
def ExportChecks (intersects : View → View → Bool) (view : α → View)
    (args : List α) (outs : List UInt64) : Prop :=
  guardChecks valid intersects view (fun a => (view a).mode) resultAt args outs

private theorem exportChecks_iff {test : View → View → Bool}
    (same : ∀ {a b}, valid a → valid b → test a b = overlap a b)
    (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks test view args outs ↔ admit (outs.map resultAt ++ args.map view) := by
  have apart (a b : View) (ha : valid a) (hb : valid b) :
      test a b = false ↔ a.loan.span.disjoint b.loan.span := by
    rw [same ha hb, no_overlap_iff]
  rw [ExportChecks, guardChecks_iff (fun v => v.loan.span) apart, admit_iff]
  simp only [valid_iff, List.forall_mem_append, List.forall_mem_map, List.pairwise_append,
    List.pairwise_map, View.loan, resultAt, and_assoc]

/-- The multi-result wrapper checks the result rows, the view rows, and each
    result against each view. Together these admit exactly the compatible loans. -/
theorem export_results_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks overlap view args outs ↔ admit (outs.map resultAt ++ args.map view) = true :=
  exportChecks_iff (fun _ _ => rfl) view args outs

/-- The conditions rendered for a byte-view export accept exactly the calls
    admitted by the memory model, for any number and ordering of arguments. -/
theorem export_guards_iff (view : α → View) (args : List α) (out : UInt64) :
    (valid (resultAt out) = true ∧
      ∀ row ∈ guardRows (fun a => (view a).mode == .write) args,
        (valid (view row.1) = true ∧ overlap (view row.1) (resultAt out) = false) ∧
        ∀ b ∈ row.2, overlap (view row.1) (view b) = false) ↔
      admit (resultAt out :: args.map view) = true := by
  simpa [ExportChecks, guardChecks, guardRows] using export_results_iff view args [out]

/-- Unsigned offset comparisons admit the same inputs and outputs as the loan model. -/
theorem export_offset_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks overlapOffset view args outs ↔ admit (outs.map resultAt ++ args.map view) = true :=
  exportChecks_iff overlapOffset_eq view args outs

theorem export_bounds_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks boundsOverlap view args outs ↔ admit (outs.map resultAt ++ args.map view) = true :=
  exportChecks_iff bounds_overlap_eq view args outs

/-- Nested readers retain the parent's extent. Two such loans may coexist
    even when the original byte view was exclusive. -/
theorem readOnly_reborrow (v : View) :
    let child := ({ v with mode := .read }).loan
    child.reborrow v.loan ∧ child.compatible child := by
  simp [View.loan, Loan.reborrow, Span.within, Loan.grants, Loan.compatible]

/-- Empty byte and word views add no address or alias constraints. Results
    still go through their ordinary checks, including result/result aliases. -/
theorem empty_view_checks (v : View) (empty : v.size = 0) (outs : List UInt64) :
    ExportChecks overlapOffset id [v] outs ↔ ExportChecks overlapOffset id [] outs := by
  simp [ExportChecks, guardChecks, guardRows, valid, overlapOffset, empty]

theorem empty_word_view (base : UInt64) (alignment : Nat) :
    wordView? base 0 alignment = some ⟨base,0,.read⟩ := by
  simp [wordView?]

private abbrev wordLimit : UInt64 := UInt64.ofNat ((UInt64.size-1)/8)

/-- Admission used for a mandatory host word span on the 64-bit ABI. -/
def requiredCount (count last : UInt64) : Bool :=
  last < wordLimit && decide (count - (last+1) ≤ wordLimit - (last+1))

theorem requiredCount_iff (count last : UInt64) :
    requiredCount count last = true ↔
      last.toNat < count.toNat ∧ count.toNat ≤ (UInt64.size-1)/8 := by
  have limit : wordLimit.toNat = (UInt64.size-1)/8 := by decide
  by_cases inside : last < wordLimit
  · have small := UInt64.lt_iff_toNat_lt.mp inside
    have below : wordLimit.toNat < 2^64 := UInt64.toNat_lt _
    have next : (last+1).toNat = last.toNat + 1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change last.toNat + 1 < 2^64; omega)]
      rfl
    have ordered : last+1 ≤ wordLimit := UInt64.le_iff_toNat_le.mpr (next ▸ (show last.toNat+1 ≤ wordLimit.toNat by omega))
    simp only [requiredCount, Bool.and_eq_true, decide_eq_true_eq,
      unsigned_between count (last+1) wordLimit ordered, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      next, limit]
    omega
  · have outside : ¬ last.toNat < wordLimit.toNat := fun h => inside (UInt64.lt_iff_toNat_lt.mpr h)
    have no : requiredCount count last = false := by
      simp only [requiredCount, decide_eq_false inside, Bool.false_and]
    rw [no]
    constructor
    · intro h; cases h
    · rintro ⟨lt, cap⟩
      have upper : count.toNat ≤ wordLimit.toNat := by simpa only [limit] using cap
      exact (outside (Nat.lt_of_lt_of_le lt upper)).elim

/-- Replacing the alignment/count conversion with the required interval keeps
    exactly the original admitted word views whose last required element exists. -/
theorem required_word_view (base count last : UInt64) (alignment : Nat) :
    (requiredCount count last = true ∧ base.toNat % alignment = 0) ↔
      last.toNat < count.toNat ∧ ∃ v, wordView? base count alignment = some v := by
  rw [requiredCount_iff]
  constructor
  · rintro ⟨⟨fits,cap⟩,aligned⟩
    exact ⟨fits,_,wordView_some_iff.mpr ⟨cap,Or.inr aligned,rfl⟩⟩
  · rintro ⟨fits,v,entry⟩
    obtain ⟨cap,empty | aligned,_⟩ := wordView_some_iff.mp entry
    · simp [empty] at fits
    · exact ⟨⟨fits,cap⟩,aligned⟩

end Vive.Core.ByteRanges
