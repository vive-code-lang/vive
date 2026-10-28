import Vive.Values.ByteRanges.AddressWord

/-! Borrowed buffers at the 64-bit C boundary. The host supplies live storage
    for each nonempty view and each aligned writable result word. Address arithmetic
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

/-- Inclusive final addresses avoid selecting a subtraction direction for each pair. -/
def overlapLast (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false
  else decide (a.base ≤ b.base + (b.size - 1) ∧ b.base ≤ a.base + (a.size - 1))

private theorem last_toNat (v : View) (fits : valid v = true) (nonempty : v.size ≠ 0) :
    (v.base + (v.size - 1)).toNat = v.base.toNat + v.size.toNat - 1 := by
  have positive : v.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using nonempty
  have one : 1 ≤ v.size := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have bound := ((valid_iff v).mp fits).resolve_left nonempty
  have small : v.base.toNat + (v.size.toNat - 1) < 2^64 := by
    simp [UInt64.size] at bound
    omega
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ one]
  simp only [UInt64.toNat_one, Nat.mod_eq_of_lt small]
  omega

theorem overlapLast_eq (va : valid a = true) (vb : valid b = true) :
    overlapLast a b = overlap a b := by
  by_cases ha : a.size = 0
  · simp [overlapLast, overlap, ha]
  by_cases hb : b.size = 0
  · simp [overlapLast, overlap, hb]
  have na : a.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using ha
  have nb : b.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hb
  have equivalent : overlapLast a b = false ↔ overlap a b = false := by
    rw [no_overlap_iff]
    simp [overlapLast, ha, hb, UInt64.le_iff_toNat_le, last_toNat a va ha, last_toNat b vb hb,
      View.loan, Span.disjoint]
    omega
  cases l : overlapLast a b <;> cases r : overlap a b <;> simp_all

/-- Once a view has passed validation, its inclusive bounds can be reused in
    every writer pair. A nonempty view cannot begin at address zero. -/
def bounds (v : View) : UInt64 × UInt64 :=
  if v.size = 0 then (0xffffffffffffffff, 0) else (v.base, v.base + (v.size - 1))

def boundsOverlap (a b : View) : Bool :=
  decide ((bounds a).1 ≤ (bounds b).2 ∧ (bounds b).1 ≤ (bounds a).2)

/-- Opening the bounds rejects a wrapped final byte before any pair is tested. -/
def opens (v : View) : Bool :=
  v.size == 0 || (v.base != 0 && decide (v.base ≤ v.base + (v.size - 1)))

namespace AddressWord

def ofView (v : View) : Range 64 := ⟨v.base.toBitVec, v.size.toBitVec⟩

theorem toBitVec64_eq_zero (x : UInt64) : x.toBitVec = 0#64 ↔ x = 0 := UInt64.toBitVec_inj

theorem opens64 (v : View) : (ofView v).opens = ByteRanges.opens v := by
  apply Bool.eq_iff_iff.mpr
  simp [Range.opens, Range.last, ofView, ByteRanges.opens, UInt64.le_iff_toBitVec_le, toBitVec64_eq_zero]

theorem bounds64 (v : View) : (ofView v).bounds =
    ((ByteRanges.bounds v).1.toBitVec, (ByteRanges.bounds v).2.toBitVec) := by
  by_cases h : v.size = 0
  · simp [ofView, Range.bounds, ByteRanges.bounds, h, BitVec.allOnes]
  · simp [ofView, Range.bounds, Range.last, ByteRanges.bounds, h, toBitVec64_eq_zero]

theorem overlap64 (a b : View) : overlap (ofView a) (ofView b) = ByteRanges.boundsOverlap a b := by
  rw [overlap, bounds64, bounds64]
  rfl

end AddressWord

theorem opens_eq_valid (v : View) : opens v = valid v := by
  apply Bool.eq_iff_iff.mpr
  rw [← AddressWord.opens64, AddressWord.opens_iff (by decide), valid_iff]
  simp [AddressWord.ofView, AddressWord.toBitVec64_eq_zero, View.fits, UInt64.size]

theorem bounds_overlap_eq (va : valid a = true) (vb : valid b = true) :
    boundsOverlap a b = overlap a b := by
  have opened := fun (v : View) (h : valid v = true) => (AddressWord.opens64 v).trans ((opens_eq_valid v).trans h)
  have equivalent := AddressWord.no_overlap_iff (by decide) _ _ (opened a va) (opened b vb)
  rw [AddressWord.overlap64] at equivalent
  have decisions : boundsOverlap a b = false ↔ overlap a b = false :=
    equivalent.trans (no_overlap_iff a b).symm
  cases x : boundsOverlap a b <;> cases y : overlap a b <;> simp_all

/-- The last byte of the second range falls within one unsigned interval starting
    at the first base. If the interval's width overflows, any two valid ranges intersect. -/
def overlapOffset (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false else
    let tail := b.size - 1
    let width := a.size + tail
    decide (width < a.size ∨ b.base + tail - a.base < width)

private theorem mod_once {n u : Nat} (h : n < u + u) :
    n % u = if n < u then n else n - u := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem overlapOffset_eq (va : valid a = true) (vb : valid b = true) :
    overlapOffset a b = overlap a b := by
  rw [← overlapLast_eq va vb]
  by_cases ha : a.size = 0
  · simp [overlapOffset, overlapLast, ha]
  by_cases hb : b.size = 0
  · simp [overlapOffset, overlapLast, hb]
  have na : a.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using ha
  have nb : b.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hb
  have one : 1 ≤ b.size := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have tail : (b.size - 1).toNat = b.size.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ one]; rfl
  have aw := a.size.toNat_lt
  have ab := a.base.toNat_lt
  have bw := b.size.toNat_lt
  have boundsA := ((valid_iff a).mp va).resolve_left ha
  have boundsB := ((valid_iff b).mp vb).resolve_left hb
  simp only [UInt64.size] at aw ab bw boundsA boundsB
  have width := @mod_once (a.size.toNat + (b.size.toNat - 1)) (2^64) (by omega)
  have dist := @mod_once (2^64 - a.base.toNat + (b.base.toNat + b.size.toNat - 1)) (2^64) (by omega)
  simp only [overlapOffset, overlapLast, ha, hb, or_self, ite_false]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
      last_toNat b vb hb, UInt64.toNat_add, tail, UInt64.le_iff_toNat_le,
      UInt64.le_iff_toNat_le, last_toNat a va ha, last_toNat b vb hb, width, dist]
  split <;> split <;> omega

/-- Equal positive extents aligned to their width overlap only at the same
    address. The C helper uses this fact when Clang knows the alignment. -/
theorem overlapOffset_aligned (a b : View) (va : valid a = true) (vb : valid b = true)
    (width i j : Nat) (positive : 0 < width)
    (alen : a.size.toNat = width) (blen : b.size.toNat = width)
    (astart : a.base.toNat = width * i) (bstart : b.base.toNat = width * j) :
    overlapOffset a b = false ↔ a.base ≠ b.base := by
  rw [overlapOffset_eq va vb, no_overlap_iff]
  have nonempty : width ≠ 0 := by omega
  simp [View.loan, Span.disjoint, alen, blen, astart, bstart, nonempty, ← UInt64.toNat_inj]
  constructor
  · rintro (h | h) eq <;> omega
  · intro ne
    have different : i ≠ j := fun eq => ne (congrArg (width * ·) eq)
    by_cases ij : i < j
    · left
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left width (Nat.succ_le_of_lt ij)
    · right
      have ji : j.succ ≤ i := by omega
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left width ji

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

private theorem writerPair (a b : View) :
    ((a.mode == .write || b.mode == .write) → overlap a b = false) ↔
      a.loan.compatible b.loan := by
  cases ha : a.mode <;> cases hb : b.mode <;>
    simp [ha, hb, no_overlap_iff, Loan.compatible, View.loan]

private theorem withResult (v : View) (out : UInt64) :
    overlap v (resultAt out) = false ↔ (resultAt out).loan.compatible v.loan := by
  rw [no_overlap_iff]
  simp [Loan.compatible, resultAt, View.loan, Span.disjoint, or_assoc, or_left_comm, or_comm]

/-- The conditions rendered for a byte-view export accept exactly the calls
    admitted by the memory model, for any number and ordering of arguments. -/
theorem export_guards_iff (view : α → View) (args : List α) (out : UInt64) :
    (valid (resultAt out) = true ∧
      ∀ row ∈ guardRows (fun a => (view a).mode == .write) args,
        (valid (view row.1) = true ∧ overlap (view row.1) (resultAt out) = false) ∧
        ∀ b ∈ row.2, overlap (view row.1) (view b) = false) ↔
      admit (resultAt out :: args.map view) = true := by
  rw [guardRows_iff (fun a => (view a).mode == .write)
       (fun a => valid (view a) = true ∧ overlap (view a) (resultAt out) = false)
       (fun a b => overlap (view a) (view b) = false) args, admit_iff]
  simp only [valid_iff, withResult, writerPair, List.forall_mem_cons, List.forall_mem_map,
             List.pairwise_cons, List.pairwise_map, forall_and, and_assoc]

/-- Checks emitted for result/result, input/result and writer/input pairs. -/
def ExportChecks (intersects : View → View → Bool) (view : α → View)
    (args : List α) (outs : List UInt64) : Prop :=
  ((∀ row ∈ guardRows (fun _ => true) outs,
        valid (resultAt row.1) = true ∧ ∀ b ∈ row.2, intersects (resultAt row.1) (resultAt b) = false) ∧
     ∀ row ∈ guardRows (fun a => (view a).mode == .write) args,
        (valid (view row.1) = true ∧ ∀ out ∈ outs, intersects (view row.1) (resultAt out) = false) ∧
        ∀ b ∈ row.2, intersects (view row.1) (view b) = false)

/-- Every row validates its extent. Changing the overlap test on invalid extents
    cannot change complete-call admission, even if a pair is visited first. -/
private theorem exportChecks_transfer {test other : View → View → Bool}
    (same : ∀ {a b}, valid a = true → valid b = true → test a b = other a b)
    (ok : ExportChecks test view args outs) : ExportChecks other view args outs := by
  unfold ExportChecks at ok ⊢
  rw [guardRows_iff (fun _ => true) (fun o => valid (resultAt o) = true)
       (fun a b => test (resultAt a) (resultAt b) = false) outs,
      guardRows_iff (fun a => (view a).mode == .write)
       (fun a => valid (view a) = true ∧ ∀ o ∈ outs, test (view a) (resultAt o) = false)
       (fun a b => test (view a) (view b) = false) args] at ok
  rw [guardRows_iff (fun _ => true) (fun o => valid (resultAt o) = true)
       (fun a b => other (resultAt a) (resultAt b) = false) outs,
      guardRows_iff (fun a => (view a).mode == .write)
       (fun a => valid (view a) = true ∧ ∀ o ∈ outs, other (view a) (resultAt o) = false)
       (fun a b => other (view a) (view b) = false) args]
  simp only [forall_and] at ok ⊢
  obtain ⟨⟨outFit, outPairs⟩, ⟨argFit, cross⟩, argPairs⟩ := ok
  refine ⟨⟨outFit, outPairs.imp_of_mem ?_⟩, ⟨argFit, ?_⟩, argPairs.imp_of_mem ?_⟩
  · intro a b ha hb holds active
    rw [← same (outFit a ha) (outFit b hb)]
    exact holds active
  · intro a ha b hb
    rw [← same (argFit a ha) (outFit b hb)]
    exact cross a ha b hb
  · intro a b ha hb holds active
    rw [← same (argFit a ha) (argFit b hb)]
    exact holds active

/-- The multi-result wrapper checks the result rows, the view rows, and each
    result against each view. Together these admit exactly the compatible loans. -/
theorem export_results_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks overlap view args outs ↔ admit (outs.map resultAt ++ args.map view) = true := by
  unfold ExportChecks
  have pair (a b : UInt64) : overlap (resultAt a) (resultAt b) = false ↔
      (resultAt a).loan.compatible (resultAt b).loan := by
    simp [no_overlap_iff, Loan.compatible, resultAt, View.loan]
  rw [guardRows_iff (fun _ => true) (fun o => valid (resultAt o) = true)
       (fun a b => overlap (resultAt a) (resultAt b) = false) outs,
      guardRows_iff (fun a => (view a).mode == .write)
       (fun a => valid (view a) = true ∧ ∀ out ∈ outs, overlap (view a) (resultAt out) = false)
       (fun a b => overlap (view a) (view b) = false) args, admit_iff]
  simp only [Bool.true_or, true_implies, pair, valid_iff, withResult, writerPair, List.forall_mem_append,
             List.forall_mem_map, List.pairwise_append, List.pairwise_map, forall_and]
  constructor
  · rintro ⟨⟨oa, op⟩, ⟨va, cross⟩, vp⟩
    exact ⟨⟨oa, va⟩, op, vp, fun o ho v hv => cross v hv o ho⟩
  · rintro ⟨⟨oa, va⟩, op, vp, cross⟩
    exact ⟨⟨oa, op⟩, ⟨va, fun v hv o ho => cross o ho v hv⟩, vp⟩

/-- Unsigned offset comparisons admit the same inputs and outputs as the loan model. -/
theorem export_offset_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks overlapOffset view args outs ↔ admit (outs.map resultAt ++ args.map view) = true := by
  rw [← export_results_iff]
  exact ⟨exportChecks_transfer (fun ha hb => overlapOffset_eq ha hb),
         exportChecks_transfer (fun ha hb => (overlapOffset_eq ha hb).symm)⟩

theorem export_bounds_iff (view : α → View) (args : List α) (outs : List UInt64) :
    ExportChecks boundsOverlap view args outs ↔ admit (outs.map resultAt ++ args.map view) = true := by
  rw [← export_results_iff]
  exact ⟨exportChecks_transfer (fun ha hb => bounds_overlap_eq ha hb),
         exportChecks_transfer (fun ha hb => (bounds_overlap_eq ha hb).symm)⟩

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
  simp [ExportChecks, guardRows, valid, overlapOffset, empty]

theorem empty_word_view (base : UInt64) (alignment : Nat) :
    wordView? base 0 alignment = some ⟨base,0,.read⟩ := by
  simp [wordView?]

/-- A size_t subtraction can combine a required minimum with the upper
    representable word count. Wrapped smaller counts fall above the interval. -/
theorem unsigned_between (x lo hi : UInt64) (ordered : lo ≤ hi) :
    x - lo ≤ hi - lo ↔ lo ≤ x ∧ x ≤ hi := by
  have cap := UInt64.toNat_lt hi
  have bot := UInt64.toNat_lt lo
  have value := UInt64.toNat_lt x
  rw [UInt64.le_iff_toNat_le] at ordered
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ordered)]
  rw [UInt64.toNat_sub]
  rw [@mod_once (2^64 - lo.toNat + x.toNat) (2^64) (by omega)]
  split <;> omega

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

end Vive.Values.ByteRanges
