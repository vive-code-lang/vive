import Vive.Memory
import Vive.Core.ByteRanges.Guards

/-! Unsigned host extents and their loan permissions at any positive address width. -/
namespace Vive.Core.ByteRanges.AddressWord
open Vive.Memory

structure Range (w : Nat) where
  base : BitVec w
  bytes : BitVec w

def Range.span (r : Range w) : Span := ⟨0, r.base.toNat, r.bytes.toNat⟩

/-- C computes this endpoint in the unsigned pointer word. -/
def Range.last (r : Range w) := r.base + (r.bytes - 1)

def Range.opens (r : Range w) := r.bytes == 0 || (r.base != 0 && decide (r.base ≤ r.last))

def Range.bounds (r : Range w) : BitVec w × BitVec w :=
  if r.bytes = 0 then (BitVec.allOnes w, 0) else (r.base, r.last)

def overlap (a b : Range w) := decide (a.bounds.1 ≤ b.bounds.2 ∧ b.bounds.1 ≤ a.bounds.2)

private theorem positive (x : BitVec w) (h : x ≠ 0) : 0 < x.toNat := by
  by_cases z : x.toNat = 0
  · exact False.elim (h (BitVec.eq_of_toNat_eq (by simpa using z)))
  · omega

private theorem last_nat (hw : 0 < w) (r : Range w) (hn : r.bytes ≠ 0) :
    r.last.toNat = (r.base.toNat + (r.bytes.toNat - 1)) % 2^w := by
  have n := positive r.bytes hn
  have one_nat : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have one : (1 : BitVec w) ≤ r.bytes := BitVec.le_def.mpr (by rw [one_nat]; omega)
  rw [Range.last, BitVec.toNat_add, BitVec.toNat_sub_of_le one, one_nat]

/-- A nonempty interval opens precisely when its first byte is nonnull and its
    mathematical one-past address fits up to and including the address-space size. -/
theorem opens_iff (hw : 0 < w) (r : Range w) :
    r.opens = true ↔ r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w) := by
  by_cases empty : r.bytes = 0
  · simp [Range.opens, empty]
  have size := positive r.bytes empty
  have small := r.bytes.isLt
  have base := r.base.isLt
  have last := last_nat hw r empty
  by_cases fits : r.base.toNat + r.bytes.toNat ≤ 2^w
  · rw [Nat.mod_eq_of_lt (by omega)] at last
    have le : r.base ≤ r.last := BitVec.le_def.mpr (by omega)
    simp [Range.opens, empty, fits, le]
  · have wraps : 2^w ≤ r.base.toNat + (r.bytes.toNat - 1) := by omega
    rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (by omega)] at last
    have tooSmall : ¬r.base ≤ r.last := fun le => by have := BitVec.le_def.mp le; omega
    simp [Range.opens, empty, fits, tooSmall]

private theorem live_last (hw : 0 < w) (r : Range w) (ok : r.opens = true) (hn : r.bytes ≠ 0) :
    0 < r.base.toNat ∧ r.last.toNat = r.base.toNat + r.bytes.toNat - 1 := by
  obtain ⟨base, fit⟩ := ((opens_iff hw r).mp ok).resolve_left hn
  have n := positive r.bytes hn
  have last := last_nat hw r hn
  rw [Nat.mod_eq_of_lt (by omega)] at last
  exact ⟨positive r.base base, by omega⟩

private theorem empty_bounds (r : Range w) (h : r.bytes = 0) :
    r.bounds = (BitVec.allOnes w, 0) := if_pos h

private theorem live_bounds (r : Range w) (h : r.bytes ≠ 0) :
    r.bounds = (r.base, r.last) := if_neg h

/-- The C comparison on two opened inclusive ranges is exactly the overlap
    relation on the existing half-open Core memory spans, including empty views. -/
theorem no_overlap_iff (hw : 0 < w) (a b : Range w) (oa : a.opens = true) (ob : b.opens = true) :
    overlap a b = false ↔ a.span.disjoint b.span := by
  by_cases ea : a.bytes = 0 <;> by_cases eb : b.bytes = 0
  · rw [overlap, empty_bounds a ea, empty_bounds b eb]
    have := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    simp [Range.span, Span.disjoint, ea, eb, BitVec.le_def]
    omega
  · have pos := (live_last hw b ob eb).1
    rw [overlap, empty_bounds a ea, live_bounds b eb]
    simp [Range.span, Span.disjoint, ea, BitVec.le_def]
    omega
  · have pos := (live_last hw a oa ea).1
    rw [overlap, live_bounds a ea, empty_bounds b eb]
    simp [Range.span, Span.disjoint, eb, BitVec.le_def]
    omega
  · obtain ⟨_, lastA⟩ := live_last hw a oa ea
    obtain ⟨_, lastB⟩ := live_last hw b ob eb
    have n := positive a.bytes ea
    have m := positive b.bytes eb
    rw [overlap, live_bounds a ea, live_bounds b eb]
    simp [Range.span, Span.disjoint, BitVec.le_def, lastA, lastB]
    omega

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
  cases ma <;> cases mb <;> simp [Loan.compatible, no_overlap_iff hw a b oa ob]

/-- The same guard-row selector the emitter uses checks exactly the open
    extents and pairwise permissions of any list of descriptors. An output
    word has an eight-byte extent when its width can represent 8. -/
theorem rows_iff (hw : 0 < w) (args : List α) (range : α → Range w) (mode : α → Mode) :
    (∀ row ∈ guardRows (fun x => mode x == .write) args,
      (range row.1).opens = true ∧ ∀ b ∈ row.2, overlap (range row.1) (range b) = false) ↔
    (∀ a ∈ args, let r := range a
       r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w)) ∧
      args.Pairwise (fun a b => (Loan.mk (range a).span (mode a)).compatible ⟨(range b).span, mode b⟩) := by
  rw [guardRows_iff (fun x => mode x == .write) (fun a => (range a).opens = true)
    (fun a b => overlap (range a) (range b) = false) args]
  constructor
  · rintro ⟨opened, pairs⟩
    exact ⟨fun a ha => (opens_iff hw _).mp (opened a ha),
      pairs.imp_of_mem fun ha hb => (guarded_pair_iff hw _ _ _ _ (opened _ ha) (opened _ hb)).mp⟩
  · rintro ⟨fits, pairs⟩
    have opened := fun a ha => (opens_iff hw (range a)).mpr (fits a ha)
    exact ⟨opened, pairs.imp_of_mem fun ha hb =>
      (guarded_pair_iff hw _ _ _ _ (opened _ ha) (opened _ hb)).mpr⟩

/-- A nonempty typed host view needs aligned bytes that fit both size_t
    and the remaining address space. The native guard divides first. -/
def elementLimit (base : BitVec w) (sizeMax size alignment : Nat) : Nat :=
  if base ≠ 0 ∧ base.toNat % alignment = 0 then min sizeMax (2^w - base.toNat) / size else 0

/-- Unsigned negation of a flat address counts bytes through the last address.
    The null word has capacity zero. -/
private theorem negated_extent (base : BitVec w) :
    (-base).toNat = if base = 0 then 0 else 2^w - base.toNat := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact BitVec.toNat_neg_of_pos (positive base h)

theorem opens_negated_extent (hw : 0 < w) (r : Range w) :
    r.opens = true ↔ r.bytes ≤ -r.base := by
  rw [opens_iff hw, BitVec.le_def, negated_extent]
  have addr := r.base.isLt
  have empty : r.bytes = 0 ↔ r.bytes.toNat = 0 :=
    ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  rw [empty]
  by_cases h : r.base = 0
  · simp only [ne_eq, h, not_true_eq_false, false_and, or_false, ite_true]
    omega
  · simp only [ne_eq, h, not_false_eq_true, true_and, ite_false]
    omega

theorem elementLimit_negated_extent (base : BitVec w) (size alignment : Nat) :
    elementLimit base (2^w - 1) size alignment =
      if base.toNat % alignment = 0 then (-base).toNat / size else 0 := by
  rw [elementLimit, negated_extent]
  by_cases h : base = 0
  · simp [h]
  · have bound := positive base h
    have room : min (2^w - 1) (2^w - base.toNat) = 2^w - base.toNat := by omega
    simp only [ne_eq, h, not_false_eq_true, true_and, if_false, room]

theorem elements_open_iff (hw : 0 < w) (base : BitVec w) (count sizeMax size alignment : Nat)
    (hs : 0 < size) :
    let r : Range w := ⟨base, BitVec.ofNat w (count * size)⟩
    count ≤ elementLimit base sizeMax size alignment ↔
      (count = 0 ∨ base.toNat % alignment = 0) ∧ count * size ≤ sizeMax ∧
      r.bytes.toNat = count * size ∧ r.opens = true := by
  dsimp only
  rw [opens_iff hw]
  by_cases empty : count = 0
  · simp [empty]
  have extent := Nat.mul_pos (Nat.pos_of_ne_zero empty) hs
  have addr := base.isLt
  constructor
  · intro valid
    unfold elementLimit at valid
    split at valid
    · rename_i ok
      rw [Nat.le_div_iff_mul_le hs, Nat.le_min] at valid
      have live := positive base ok.1
      have length : (BitVec.ofNat w (count * size)).toNat = count * size :=
        Nat.mod_eq_of_lt (by omega)
      exact ⟨.inr ok.2, valid.1, length, .inr ⟨ok.1, by dsimp only; omega⟩⟩
    · omega
  · rintro ⟨align,bounded,len,open_⟩
    have nonempty : BitVec.ofNat w (count * size) ≠ 0 := by
      intro h
      have z : count * size = 0 := by simpa [h] using len.symm
      omega
    obtain ⟨live, fits⟩ := open_.resolve_left nonempty
    rw [elementLimit, if_pos ⟨live,align.resolve_left empty⟩, Nat.le_div_iff_mul_le hs, Nat.le_min]
    exact ⟨bounded,by dsimp only at fits; omega⟩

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

def Range.fits (r : Range w) := r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w)
def Range.loan (r : Range w) (m : Mode) : Loan := ⟨r.span, m⟩
/-- A scalar result uses the width's representation of the byte count 8.
    Its mathematical extent is eight bytes under the premise of `wordAt_span`. -/
def wordAt (p : BitVec w) : Range w := ⟨p, 8⟩

theorem wordAt_span (space : 8 < 2^w) (p : BitVec w) :
    (wordAt p).span = ⟨0, p.toNat, 8⟩ := by
  simp [wordAt, Range.span, BitVec.toNat_ofNat, Nat.mod_eq_of_lt space]

/-- The wrapper opens result words and all views, then checks result/result,
    view/result and all view/view pairs selected by the production guard rows. -/
def splitChecks (view : α → Range w) (mode : α → Mode) (args : List α) (outs : List (BitVec w)) :=
  (∀ row ∈ guardRows (fun _ => true) outs,
    (wordAt row.1).opens = true ∧ ∀ b ∈ row.2, overlap (wordAt row.1) (wordAt b) = false) ∧
  (∀ row ∈ guardRows (fun a => mode a == .write) args,
    ((view row.1).opens = true ∧ ∀ out ∈ outs, overlap (view row.1) (wordAt out) = false) ∧
      ∀ b ∈ row.2, overlap (view row.1) (view b) = false)

private theorem with_output (hw : 0 < w) (a b : Range w) (ma : Mode) (oa : a.opens = true)
    (ob : b.opens = true) : overlap a b = false ↔ (b.loan .write).compatible (a.loan ma) := by
  rw [no_overlap_iff hw a b oa ob]
  simp [Loan.compatible, Range.loan, Range.span, Span.disjoint, or_left_comm, or_assoc, or_comm]

private theorem output_pair (hw : 0 < w) (a b : Range w) (oa : a.opens = true) (ob : b.opens = true) :
    overlap a b = false ↔ (a.loan .write).compatible (b.loan .write) := by
  simp [no_overlap_iff hw a b oa ob, Range.loan, Loan.compatible]

/-- This relates rows of represented descriptors at every positive width.
    Interpreting each result as eight physical bytes also requires `8 < 2^w`.
    At widths 1, 2 and 3 its represented length is zero. -/
theorem splitChecks_iff (hw : 0 < w) (view : α → Range w) (mode : α → Mode)
    (args : List α) (outs : List (BitVec w)) : splitChecks view mode args outs ↔
    (∀ o ∈ outs, (wordAt o).fits) ∧ (∀ a ∈ args, (view a).fits) ∧
      ((outs.map (fun o => (wordAt o).loan .write)) ++ args.map (fun a => (view a).loan (mode a))).Pairwise Loan.compatible := by
  unfold splitChecks
  rw [guardRows_iff (fun _ => true) (fun o => (wordAt o).opens = true)
       (fun a b => overlap (wordAt a) (wordAt b) = false) outs,
      guardRows_iff (fun a => mode a == .write)
       (fun a => (view a).opens = true ∧ ∀ o ∈ outs, overlap (view a) (wordAt o) = false)
       (fun a b => overlap (view a) (view b) = false) args]
  simp only [Bool.true_or, true_implies, forall_and, List.pairwise_append, List.pairwise_map, List.forall_mem_map]
  constructor
  · rintro ⟨⟨oo,op⟩,⟨⟨va,cross⟩,vp⟩⟩
    refine ⟨fun o ho => (opens_iff hw _).mp (oo o ho), fun a ha => (opens_iff hw _).mp (va a ha),
      op.imp_of_mem (fun ha hb => (output_pair hw _ _ (oo _ ha) (oo _ hb)).mp),
      vp.imp_of_mem (fun ha hb => ?_), fun o ho a ha => (with_output hw _ _ _ (va a ha) (oo o ho)).mp (cross a ha o ho)⟩
    exact (guarded_pair_iff hw _ _ _ _ (va _ ha) (va _ hb)).mp
  · rintro ⟨outFits,inFits,op,vp,cross⟩
    have oo := fun o ho => (opens_iff hw (wordAt o)).mpr (outFits o ho)
    have va := fun a ha => (opens_iff hw (view a)).mpr (inFits a ha)
    refine ⟨⟨oo, op.imp_of_mem (fun ha hb => (output_pair hw _ _ (oo _ ha) (oo _ hb)).mpr)⟩,
      ⟨⟨va, fun a ha o ho => (with_output hw _ _ _ (va a ha) (oo o ho)).mpr (cross o ho a ha)⟩,
       vp.imp_of_mem (fun ha hb => ?_)⟩⟩
    exact (guarded_pair_iff hw _ _ _ _ (va _ ha) (va _ hb)).mpr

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
