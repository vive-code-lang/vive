-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Pitched
import Vive.Core.Optimize.Loops.Lanes.SpanProof
import Vive.Core.FieldSlice
import Vive.Core.RowWindows
import Vive.Core.ByteRanges

namespace Vive.Core.Loops.Lanes

variable {p : CheckedProc}

/-- In a fitted compacting prefix, committing any earlier output leaves
    every later input intact, including across group boundaries. -/
theorem Span.compacts_before {dst src : Span} (compact : dst.compacts src)
    (origin i j : Nat) (earlier : i < j) :
    dst.indexAt origin i + dst.layout.bytes ≤ src.indexAt origin j := by
  simp only [compacts, contiguous, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at compact
  obtain ⟨⟨⟨⟨_, ⟨d, width⟩⟩, ⟨s, _⟩⟩, offsets⟩, scales⟩ := compact
  have steps := Nat.mul_le_mul (Nat.le_of_lt scales) (show i + 1 ≤ j from earlier)
  simp only [Nat.mul_add, Nat.mul_one] at steps
  simp only [indexAt, d, s, Nat.div_one]
  omega

private theorem same_layout {x y : ByteLayout} (hit : x == y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

/-- The values used by the emitted span tests before the first group. -/
structure Preflight where
  word : Nat → UInt64
  extent : Nat → UInt64

/-- Compute the clipped origin with the same low word as the source expression. -/
theorem Capture.apply_value (b : Capture) (w : UInt64) (scale : b.scale < UInt64.size)
    (divisor : b.divisor < UInt64.size) :
    (b.apply w).toNat = (w.toNat / b.divisor * b.scale) % UInt64.size := by
  simp [Capture.apply,UInt64.toNat_mul,UInt64.toNat_div,Nat.mod_eq_of_lt scale,Nat.mod_eq_of_lt divisor]

def Span.first (s : Span) (f : Preflight) : Nat := (f.word s.cursor).toNat
def Preflight.origin (f : Preflight) (origin : Origin) : UInt64 :=
  origin.resolve (fun t => Capture.read t f.word) f.extent fun i width =>
    if (f.word i).toNat * width.toNat < UInt64.size then f.word i * width else UInt64.ofNat (UInt64.size - 1)

def Span.origin (s : Span) (f : Preflight) : Nat := ((s.base.map f.origin).getD 0).toNat
def Span.length (s : Span) (f : Preflight) : Nat := (f.extent s.view).toNat

/-- The capacity of a typed stream in complete cells. If the
    origin itself exceeds the descriptor, both counts are zero. -/
theorem Span.cell_capacity (s : Span) (f : Preflight) (base : s.base = some (.cell i width))
    (stride : s.scale = width.toNat) :
    (s.length f - s.origin f) / s.scale = s.length f / s.scale - (f.word i).toNat := by
  have positive := s.scaleFits.1
  have room := (f.extent s.view).toNat_lt
  change s.length f < UInt64.size at room
  rw [stride]
  unfold Span.origin
  rw [base]
  change (s.length f - (if (f.word i).toNat * width.toNat < UInt64.size
    then f.word i * width else UInt64.ofNat (UInt64.size - 1)).toNat) / width.toNat = _
  rw [stride] at positive
  by_cases fits : width.toNat * (f.word i).toNat ≤ s.length f
  · have ok : (f.word i).toNat * width.toNat < UInt64.size := by
      rw [Nat.mul_comm]
      exact Nat.lt_of_le_of_lt fits room
    rw [if_pos ok,UInt64.toNat_mul,Nat.mod_eq_of_lt ok,Nat.mul_comm (f.word i).toNat]
    exact Nat.sub_mul_div _ _ _ fits
  · rw [Nat.mul_comm] at fits
    have beyond := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_not_ge fits)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt beyond)]
    split
    · rename_i valid
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt valid, Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]
    · have last : (UInt64.ofNat (UInt64.size - 1)).toNat = UInt64.size - 1 := by decide
      rw [last,Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]

/-- Scalar arithmetic of `cClipPrefix`. Its multiply is reached only if
    the requested last sample is out of range. -/
def Span.clip (s : Span) (f : Preflight) (requested : Nat) : Nat :=
  let i := s.first f
  let n := s.length f
  if s.contiguous then min requested ((n - s.origin f - s.offset) / s.scale - i) else
  let count := min requested (UInt64.size - 1 - i)
  let base := s.origin f
  let last := (n - base - s.endOffset) / s.scale
  if count = 0 ∨ n < base ∨ n - base < s.endOffset ∨ last < i / s.divisor then 0
  else if last < (i + (count - 1)) / s.divisor then (last + 1) * s.divisor - i
  else count

/-- With a common cursor, clipping each stream's exclusive limit first
    gives the same prefix as repeatedly clipping the requested distance. -/
theorem clip_common_cursor (spans : List Span) (f : Preflight) (cursor stop : Nat)
    (common : ∀ s ∈ spans, s.contiguous ∧ s.cursor = cursor) :
    spans.foldl (fun n s => s.clip f n) (stop - (f.word cursor).toNat) =
      spans.foldl (fun n s => min n ((s.length f - s.origin f - s.offset) / s.scale))
        (if (f.word cursor).toNat < stop then stop else 0) - (f.word cursor).toNat := by
  have req : stop - (f.word cursor).toNat =
      (if (f.word cursor).toNat < stop then stop else 0) - (f.word cursor).toNat := by
    split <;> omega
  rw [req]
  generalize (if (f.word cursor).toNat < stop then stop else 0) = limit
  induction spans generalizing limit with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨hc, eq⟩ := common s (by simp)
    have clip : s.clip f (limit - (f.word cursor).toNat) =
        min limit ((s.length f - s.origin f - s.offset) / s.scale) - (f.word cursor).toNat := by
      simp only [Span.clip, hc, ↓reduceIte, Span.first, eq]
      omega
    simp only [List.foldl_cons, clip]
    exact ih (fun t member => common t (by simp [member])) _

/-- Unsigned subtraction at zero admits coincident row origins. -/
theorem row_gap_pred (d width : UInt64) (nonempty : width ≠ 0) :
    width - 1 ≤ d - 1 ↔ d = 0 ∨ width ≤ d := by
  have := d.toNat_lt
  have := width.toNat_lt
  simp [UInt64.le_iff_toNat_le,←UInt64.toNat_inj,UInt64.toNat_sub] at *
  omega

private theorem row_origins (a b : UInt64) :
    (max a b).toNat = max a.toNat b.toNat ∧
    (max a b - min a b).toNat = max a.toNat b.toNat - min a.toNat b.toNat := by
  rw [show max a b = if a ≤ b then b else a from rfl,show min a b = if a ≤ b then a else b from rfl]
  have := a.toNat_lt
  have := b.toNat_lt
  split <;> simp [UInt64.toNat_sub,UInt64.le_iff_toNat_le] at * <;> omega

/-- At a common cursor the guard admits equal starts (see
    `Span.sameStride_pointwise`) or disjoint envelopes (`Span.envelope_covers`). -/
theorem Span.row_separation (s t : Span) (step : s.sameStep t) (offset : s.offset = t.offset)
    (a b width : UInt64) (first lanes : Nat) (size : width.toNat = lanes * s.scale) :
    let d := max a b - min a b
    let x := s.indexAt a.toNat first
    let y := t.indexAt b.toNat first
    (d = 0 ∨ width ≤ d) ↔ x = y ∨ x + lanes * s.scale ≤ y ∨ y + lanes * t.scale ≤ x := by
  simp only [sameStep,sameStride,contiguous,Bool.and_eq_true,beq_iff_eq] at step
  obtain ⟨_,⟨⟨ds,_⟩,dt,_⟩,scale⟩ := step
  rw [scale] at size
  simp only [UInt64.le_iff_toNat_le,←UInt64.toNat_inj,show (0:UInt64).toNat = 0 from rfl,(row_origins a b).2,size,
    indexAt,ds,dt,scale,offset]
  omega

/-- Full fit of both rows without forming a wrapping endpoint. -/
theorem row_fits (len a b width : UInt64) :
    (width ≤ len ∧ max a b ≤ len - width) ↔
      a.toNat + width.toNat ≤ len.toNat ∧ b.toNat + width.toNat ≤ len.toNat := by
  have := len.toNat_lt
  have := width.toNat_lt
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_sub,(row_origins a b).1]
  omega

/-- Checking the exclusive limit against each capacity admits the entire
    requested range. This also covers an empty range. -/
theorem clip_whole (spans : List Span) (f : Preflight) (cursor stop : Nat)
    (fits : ∀ s ∈ spans, s.contiguous ∧ s.cursor = cursor ∧
      stop ≤ (s.length f - s.origin f - s.offset) / s.scale) :
    spans.foldl (fun n s => s.clip f n) (stop - (f.word cursor).toNat) =
      stop - (f.word cursor).toNat := by
  induction spans with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨hc,eq,cap⟩ := fits s (by simp)
    have whole : s.clip f (stop - (f.word cursor).toNat) = stop - (f.word cursor).toNat := by
      simp only [Span.clip, hc, ↓reduceIte, Span.first, eq]
      exact Nat.min_eq_left (Nat.sub_le_sub_right cap _)
    rw [List.foldl_cons, whole]
    exact ih (fun t member => fits t (by simp [member]))

/-- The first excluded cursor fits in a word and lies inside this batch.
    Both the multiply and the subtraction on the clipping branch are exact. -/
theorem Span.cut (s : Span) {i count last : Nat} (counted : 0 < count)
    (room : i + count < UInt64.size)
    (take : i / s.divisor ≤ last) (stop : last < (i + (count - 1)) / s.divisor) :
    i < (last+1)*s.divisor ∧ (last+1)*s.divisor < i+count ∧ (last+1)*s.divisor < UInt64.size := by
  have hi := (Nat.le_div_iff_mul_le s.divisorFits.1).mp (show last+1 ≤ _ from stop)
  have lo := (Nat.div_lt_iff_lt_mul s.divisorFits.1).mp (show i / s.divisor < last+1 by omega)
  omega

def Span.address (s : Span) (f : Preflight) (k : Nat) := s.indexAt (s.origin f) (s.first f + k)

def Span.Fit (s : Span) (f : Preflight) (k : Nat) : Prop :=
  s.first f + k < UInt64.size ∧ s.address f k + s.layout.bytes ≤ s.length f

/-- The address of a fitted payload, interpreted at native word width,
    is below the length used by the original comparison. -/
theorem Span.fit_before (s : Span) (fits : s.Fit f k) :
    (UInt64.ofNat (s.address f k)).toNat < (f.extent s.view).toNat := by
  have width : 0 < s.layout.bytes := by cases s.layout <;> decide
  have enough := fits.2
  unfold Span.length at enough
  have capacity := (f.extent s.view).toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- A fitted payload read discharges the matching nonempty-view branch. -/
theorem Span.fit_nonempty (s : Span) (fits : s.Fit f k) : (f.extent s.view == 0) = false := by
  have enough := s.fit_before fits
  have nz : f.extent s.view ≠ 0 := by
    intro hz
    rw [hz,UInt64.toNat_zero] at enough
    omega
  simp [nz]

private theorem sample_bound (s : Span) (f : Preflight) (base : s.origin f ≤ s.length f)
    (tail : s.endOffset ≤ s.length f - s.origin f)
    (limit : (s.first f+k)/s.divisor ≤ (s.length f-s.origin f-s.endOffset)/s.scale) :
    s.address f k + s.layout.bytes ≤ s.length f := by
  have room := (Nat.le_div_iff_mul_le s.scaleFits.1).mp limit
  rw [Nat.mul_comm] at room
  unfold Span.address Span.indexAt
  unfold Span.endOffset at tail room
  omega

theorem Span.clip_fits (s : Span) (f : Preflight) (count : Nat) :
    s.clip f count ≤ count ∧ ∀ k < s.clip f count, s.Fit f k := by
  have fi : s.first f < UInt64.size := (f.word s.cursor).toNat_lt
  have size : s.length f < UInt64.size := (f.extent s.view).toNat_lt
  simp only [clip]
  split
  · rename_i dense
    simp only [contiguous,Bool.and_eq_true,beq_iff_eq] at dense
    refine ⟨Nat.min_le_left .., fun k lt => ?_⟩
    let room := s.length f - s.origin f - s.offset
    have fits : s.first f + k + 1 ≤ room / s.scale := by unfold room; omega
    have small := Nat.div_le_self room s.scale
    have bytes := (Nat.le_div_iff_mul_le s.scaleFits.1).mp fits
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one] at bytes
    simp only [Fit,address,indexAt,dense.1,Nat.div_one]
    unfold room at *
    omega
  · split
    · simp
    · rename_i valid
      let i := s.first f
      let last := (s.length f-s.origin f-s.endOffset)/s.scale
      let taken := min count (UInt64.size-1-i)
      change ¬(taken = 0 ∨ s.length f < s.origin f ∨ s.length f - s.origin f < s.endOffset ∨
        last < i/s.divisor) at valid
      have bounded : taken ≤ count ∧ i + taken < UInt64.size := by unfold taken; change i < UInt64.size at fi; omega
      have sample (k) (active : k < taken) (fit : (i+k)/s.divisor ≤ last) : s.Fit f k :=
        ⟨by change i+k < UInt64.size; omega, sample_bound s f (by omega) (by omega) fit⟩
      split
      · rename_i over
        obtain ⟨low,high,_⟩ := s.cut (i:=i) (last:=last) (count:=taken) (by omega) bounded.2 (by omega) over
        change (last+1)*s.divisor - i ≤ count ∧ ∀ k < (last+1)*s.divisor - i, _
        refine ⟨by omega, fun k hk => sample k (by omega) ?_⟩
        have h := (Nat.div_lt_iff_lt_mul s.divisorFits.1).mpr (show i+k < (last+1)*s.divisor by omega)
        omega
      · rename_i within
        change ¬last < (i+(taken-1))/s.divisor at within
        refine ⟨bounded.1, fun k (hk : k < taken) => sample k hk ?_⟩
        have h : (i+k)/s.divisor ≤ (i+(taken-1))/s.divisor :=
          (Nat.le_div_iff_mul_le s.divisorFits.1).mpr
            (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
        omega

private theorem retained {s : Span} (xs seen : List Span)
    (inList : s ∈ xs ∨ s ∈ seen) : s ∈ List.eraseDups.loop xs seen := by
  induction xs generalizing seen with
  | nil => simpa [List.eraseDups.loop] using inList
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases present : seen.elem x with
    | false => apply ih; simpa [or_left_comm,or_assoc] using inList
    | true =>
      have found : x ∈ seen := by simpa using present
      apply ih
      simp only [List.mem_cons] at inList
      rcases inList with (rfl|later)|early
      · right; exact found
      · left; exact later
      · right; exact early

def Plan.clipped (plan : Plan p) (f : Preflight) (requested : Nat) :=
  plan.spans.foldl (fun n s => s.clip f n) requested

private theorem all_clipped (spans : List Span) (f : Preflight) (requested : Nat) :
    let result := spans.foldl (fun n s => s.clip f n) requested
    result ≤ requested ∧ ∀ s ∈ spans, ∀ k < result, s.Fit f k := by
  induction spans generalizing requested with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨small,tail⟩ := ih (a.clip f requested)
    have head := a.clip_fits f requested
    refine ⟨Nat.le_trans small head.1, fun s mem k active => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact head.2 k (Nat.lt_of_lt_of_le active small)
    · exact tail s later k active

private theorem Plan.required (plan : Plan p) (member : s ∈ plan.body.requiredSpans)
    (active : k < plan.clipped f n) : s.Fit f k :=
  (all_clipped plan.spans f n).2 s (retained _ _ (.inl member)) k active

/-- Every emitted read term, including one expanded from a helper, belongs
    to the preflight for this plan. Dead terms may be skipped. -/
theorem Plan.read_bound (plan : Plan p) (issued : .read s ∈ plan.body.terms)
    (active : k < plan.clipped f n) : s.Fit f k := by
  apply plan.required _ active
  simp [Body.requiredSpans,Array.mem_toList_iff.mpr (plan.body.covered s issued)]

/-- A complete pair covers the original field at the same address. -/
private theorem Span.paired_shape (s : Span) :
    s.paired.stream = s.stream ∧ s.paired.offset = s.offset ∧
    s.layout.bytes ≤ s.paired.layout.bytes ∧
    (s.layout = s.paired.layout ∨ (s.layout.bigEndian = false ∧ s.paired.layout.bigEndian = false)) := by
  unfold Span.paired
  split
  · split <;> simp_all [Span.stream, ByteLayout.bytes, ByteLayout.bigEndian]
  · simp

/-- Bound the physical pair before accessing its original field. -/
theorem Span.paired_clip_fits (s : Span) (f : Preflight) (active : k < s.paired.clip f n) :
    s.paired.Fit f k ∧ s.Fit f k := by
  obtain ⟨stream,offset,width,_⟩ := s.paired_shape
  simp only [Span.stream,Prod.mk.injEq] at stream
  obtain ⟨view,cursor,base,scale,div⟩ := stream
  have wide := (s.paired.clip_fits f n).2 k active
  refine ⟨wide, ?_⟩
  simp only [Span.Fit,Span.address,Span.first,Span.indexAt,Span.origin,Span.length,
    view,cursor,base,scale,offset,div] at wide ⊢
  omega

/-- Starting at the wrapped first address, the first k+1 descending
    fields occupy a complete interval beginning at lane k. -/
theorem Span.descending_bound (s : Span) (f : Preflight) (back : s.descending)
    (start : s.address f 0 % UInt64.size + s.layout.bytes ≤ s.length f)
    (active : k ≤ (s.address f 0 % UInt64.size) / s.layout.bytes) :
    s.address f k % UInt64.size = s.address f 0 % UInt64.size - k * s.layout.bytes ∧
    s.address f k % UInt64.size + (k+1) * s.layout.bytes ≤ s.length f := by
  simp only [descending,Bool.and_eq_true,beq_iff_eq] at back
  have positive : 0 < s.layout.bytes := by cases s.layout <;> decide
  have lo := (Nat.le_div_iff_mul_le positive).mp active
  have hi := Nat.mod_lt (s.address f 0) (by decide : 0 < UInt64.size)
  have addr : s.address f k = s.address f 0 + k*s.scale := by
    simp only [address,indexAt,back.1,Nat.add_zero,Nat.div_one,Nat.mul_add,Nat.mul_comm k s.scale,Nat.add_assoc]
  have step : k*s.scale + k*s.layout.bytes = k*UInt64.size := by rw [←Nat.mul_add,back.2]
  have split : s.address f 0 % UInt64.size + k*s.scale =
      (s.address f 0 % UInt64.size - k*s.layout.bytes) + k*UInt64.size := by omega
  have result : s.address f k % UInt64.size = s.address f 0 % UInt64.size - k*s.layout.bytes := by
    rw [addr,←Nat.mod_add_mod,split,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  exact ⟨result,by rw [Nat.add_mul,Nat.one_mul]; omega⟩

/-- An unsigned assignment to the original width discards exactly the
    second field, on either host byte order. -/
theorem Span.paired_value (s : Span) (v : Reference.ByteView) (mem : Reference.Memory) (i : Nat) :
    (v.wordAt mem i s.paired.layout).toNat % 256^s.layout.bytes =
      (v.wordAt mem i s.layout).toNat := by
  obtain ⟨_,_,width,order⟩ := s.paired_shape
  rw [←FieldSlice.pack_wordAt, ←FieldSlice.pack_wordAt, FieldSlice.pack_take _ (by simpa [FieldSlice.regionOctets])]
  congr 1
  rcases order with same | ⟨low,wide⟩
  · rw [←same]; exact List.take_of_length_le (by simp [FieldSlice.regionOctets])
  · apply List.ext_getElem (by simp [FieldSlice.regionOctets, Nat.min_eq_left width])
    intro j _ _
    simp [FieldSlice.regionOctets,low,wide]

/-- The mask and narrow unsigned cast replace exactly the low field.
    Every other bit of the resident pair survives the widened store. -/
theorem Span.paired_store (s : Span) (old value : UInt64) (bit : Nat)
    (inside : bit < 8 * s.paired.layout.bytes) :
    let bits := 8 * s.layout.bytes
    let low := (value.toNat % 2^bits).toUInt64
    ((old &&& ~~~s.layout.maxValue) ||| low).toBitVec.getLsbD bit =
      if bit < bits then value.toBitVec.getLsbD bit else old.toBitVec.getLsbD bit := by
  have fit : bit < 64 := by
    have top : s.paired.layout.bytes ≤ 8 := by cases s.paired.layout <;> decide
    omega
  have mask : s.layout.maxValue.toNat = 2^(8*s.layout.bytes)-1 := by cases s.layout <;> decide
  dsimp only
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [BitVec.getLsbD,UInt64.toNat_toBitVec,UInt64.toNat_ofNat',mask,
    Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases low : bit < 8 * s.layout.bytes <;> simp [fit,low]

/-- Every clip of the common end only reduces the original fitted prefix.
    The half-open end used to test aliases fits without wrapping too. -/
theorem PairedMap.read_bound (m : PairedMap plan sharedView) (issued : .read s ∈ plan.body.terms)
    (bounds : ∀ t ∈ m.spans, stop ≤ (t.length f - t.origin f) / t.scale)
    (active : (f.word plan.counter).toNat + k < stop) :
    s.paired.Fit f k ∧ s.address f k = s.paired.address f k ∧
    s.paired.address f k + s.paired.layout.bytes ≤ s.origin f + stop * s.scale ∧
    s.origin f + stop * s.scale ≤ s.length f := by
  have required : s ∈ plan.body.requiredSpans := by
    simp [Body.requiredSpans,Array.mem_toList_iff.mpr (plan.body.covered s issued)]
  have member : s ∈ plan.spans := retained _ _ (.inl required)
  obtain ⟨dense,cursor,offset,_⟩ := m.dense s member
  have fit := bounds s.paired (List.mem_map.mpr ⟨s,member,rfl⟩)
  obtain ⟨stream,off,_,_⟩ := s.paired_shape
  simp only [Span.stream,Prod.mk.injEq] at stream
  obtain ⟨view,c,base,step,div⟩ := stream
  have index : s.paired.first f + k < stop := by simpa [Span.first,c,cursor]
  have zero : s.paired.offset = 0 := off.trans offset
  have picked : k < s.paired.clip f stop := by
    simp only [Span.clip,dense,if_true,zero,Nat.sub_zero]
    omega
  have close := (s.paired.clip_fits f stop).2 k picked
  have span := (Nat.le_div_iff_mul_le s.paired.scaleFits.1).mp fit
  have before := Nat.mul_le_mul_right s.paired.scale (show s.paired.first f + k + 1 ≤ stop by omega)
  simp only [Span.contiguous,Bool.and_eq_true,beq_iff_eq] at dense
  refine ⟨close, by simp only [Span.address,Span.first,Span.indexAt,Span.origin,c,base,step,off,div], ?_⟩
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (s.paired.first f + k)] at before
  have past := close.2
  simp only [Span.address,Span.indexAt,dense.1,Nat.div_one,←dense.2,zero,Nat.add_zero,
    Span.origin,Span.length,view,base,step] at span before past ⊢
  omega

/-- A signed-pitch rectangle supplies the same physical capacity as the
    single-row clip on every visit. The column bound precedes construction
    of the byte width, making the word product exact. -/
theorem Span.row_capacity (s : Span) (f : Preflight) (origin pitch rows row columns : UInt64)
    (size : columns.toNat * s.scale < 2^64)
    (grid : ByteRanges.RowWindows.Fits (f.extent s.view) origin (columns * s.scale.toUInt64) pitch rows)
    (member : row < rows) (position : s.origin f = (origin + row * pitch).toNat) :
    columns.toNat ≤ (s.length f - s.origin f) / s.scale := by
  have step : s.scale < 2^64 := s.scaleFits.2
  have bytes : (columns * s.scale.toUInt64).toNat = columns.toNat * s.scale := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt step, Nat.mod_eq_of_lt (by omega)]
  apply (Nat.le_div_iff_mul_le s.scaleFits.1).mpr
  by_cases empty : columns * s.scale.toUInt64 = 0
  · rw [empty,UInt64.toNat_zero] at bytes
    omega
  have fits := (ByteRanges.RowWindows.member_exact empty grid member).1
  rw [bytes, ← position] at fits
  exact Nat.le_sub_of_add_le' fits

private theorem scale_le (spans : List Span) (base s : Span)
    (known : s.scale ≤ base.scale ∨ s ∈ spans) :
    s.scale ≤ (spans.foldl Span.wider base).scale := by
  induction spans generalizing base with
  | nil => simpa using known
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at known
    rcases known with h | rfl | h
    · left; unfold Span.wider; split <;> omega
    · left; unfold Span.wider; split <;> omega
    · exact Or.inr h

/-- The physical pairs consumed by the inner native loop all lie inside
    the tested row. The endpoint is allowed to equal the backing extent. -/
theorem PitchedMap.read_bound (m : PitchedMap plan) (f : Preflight) (arg : Arg → UInt64)
    (row : UInt64)
    (size : (arg plan.limit).toNat ≤ m.pair.widest.length f / m.pair.widest.scale)
    (grid : ∀ t (h : t ∈ m.pair.spans), ByteRanges.RowWindows.Fits (f.extent t.view) (arg (m.origin t h).2)
      (arg plan.limit * t.scale.toUInt64) (arg (m.origin t h).1) (arg m.rows))
    (position : ∀ t (h : t ∈ m.pair.spans), t.origin f = (arg (m.origin t h).2 + row * arg (m.origin t h).1).toNat)
    (member : row < arg m.rows) (active : (f.word plan.counter).toNat + k < (arg plan.limit).toNat)
    (issued : .read s ∈ plan.body.terms) :
    s.paired.Fit f k ∧ s.address f k = s.paired.address f k ∧
    s.paired.address f k + s.paired.layout.bytes ≤ s.origin f + (arg plan.limit).toNat * s.scale ∧
    s.origin f + (arg plan.limit).toNat * s.scale ≤ s.length f := by
  refine m.pair.read_bound issued ?_ active
  intro t h
  apply t.row_capacity f (arg (m.origin t h).2) (arg (m.origin t h).1) (arg m.rows) row (arg plan.limit)
    _ (grid t h) member (position t h)
  have widest : t.scale ≤ m.pair.widest.scale := scale_le _ _ _ (Or.inr h)
  have := Nat.mul_le_mul_left (arg plan.limit).toNat widest
  have := (Nat.le_div_iff_mul_le m.pair.widest.scaleFits.1).mp size
  have extent : m.pair.widest.length f < 2^64 := (f.extent m.pair.widest.view).toNat_lt
  omega

/-- Testing the order of the two windows at row zero separates the same
    physical streams in every row. Cross-row aliases keep their original
    order because the outer loop commits each row before visiting the next. -/
theorem PitchedMap.row_before {extent source target left right pitch rows row : UInt64}
    (x : ByteRanges.RowWindows.Fits extent source left pitch rows)
    (y : ByteRanges.RowWindows.Fits extent target right pitch rows)
    (l : left ≠ 0) (r : right ≠ 0) (member : row < rows)
    (before : source + left ≤ target) :
    (source + row * pitch).toNat + left.toNat ≤ (target + row * pitch).toNat := by
  have first : source.toNat + left.toNat ≤ extent.toNat := by
    rcases x with empty | empty | ⟨ok,_⟩
    · contradiction
    · simp [empty] at member
    · exact ok
  have n := extent.toNat_lt
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)] at before
  have sx := (ByteRanges.RowWindows.member_exact l x member).2
  have sy := (ByteRanges.RowWindows.member_exact r y member).2
  by_cases advance : pitch.toNat < 2^63
  · rw [if_pos advance] at sx sy
    omega
  · rw [if_neg advance] at sx sy
    omega

/-- Once an input is known to select an independent bank or the destination,
    the first arm always separates. In the other arm, cancelling the common
    base gives the same pitch and offset conditions used for a named view. -/
theorem PitchedMap.selected_window (primary : Bool) (src dst : ByteRanges.View)
    (apart : ByteRanges.overlap src dst = false) (active : dst.size ≠ 0)
    (pitch step : Prop) (x y left right : Nat) :
    let source := if primary then src else dst
    let compatible := fun i j : Nat => pitch ∧ ((step ∧ i = j) ∨ i + left ≤ j ∨ j + right ≤ i)
    (ByteRanges.overlap source dst = false ∨ compatible (source.base.toNat + x) (dst.base.toNat + y)) ↔
      (primary = true ∨ compatible x y) := by
  have same : ByteRanges.overlap dst dst = true := by
    simp [ByteRanges.overlap, active, UInt64.lt_iff_toNat_lt]
    exact Nat.pos_of_ne_zero (by simpa [← UInt64.toNat_inj] using active)
  cases primary <;> simp [apart, same, Nat.add_assoc]

/-- Cutting a pair stream short at the first destination byte preserves
    every earlier bound and removes the overlap. -/
theorem Span.cut_before (s : Span) (origin first stop : Nat) (after : origin ≤ first)
    (overlap : first < origin + stop * s.scale) :
    let cut := (first - origin) / s.scale
    cut < stop ∧ origin + cut * s.scale ≤ first := by
  refine ⟨(Nat.div_lt_iff_lt_mul s.scaleFits.1).mpr (by omega),?_⟩
  have := Nat.div_mul_le_self (first - origin) s.scale
  omega

theorem Plan.window_bound (plan : Plan p) (issued : s ∈ plan.body.windows)
    (active : k < plan.clipped f n) : s.Fit f k := by
  apply plan.required _ active
  simp [Body.requiredSpans,Array.mem_toList_iff.mpr issued]

theorem Body.fields_eq (b : Body) : b.fields = b.stores.flatMap Stores.fields := by
  unfold Body.fields
  generalize b.stores = stores
  obtain ⟨_ | ⟨out, _ | ⟨_, _⟩⟩⟩ := stores <;> try rfl
  exact (by simp : out.fields = #[out].flatMap Stores.fields)

/-- Checking the furthest field suffices for every store, even if its
    source order differs from its order in memory. -/
theorem Plan.store_bound (plan : Plan p) (issued : (s,v) ∈ plan.body.fields)
    (active : k < plan.clipped f n) : s.Fit f k := by
  rw [Body.fields_eq] at issued
  obtain ⟨out,member,field⟩ := Array.mem_flatMap.mp issued
  have covered := out.covered (s,v) field
  have last : out.window.last ∈ plan.body.requiredSpans :=
    List.mem_append_right _ (List.mem_map.mpr ⟨out,Array.mem_toList_iff.mpr member,rfl⟩)
  have guard := plan.required last active
  have same := covered.1.symm.trans out.window.same
  simp only [Span.stream,Prod.mk.injEq] at same
  obtain ⟨view,cursor,origin,_⟩ := same
  have room := (out.window.field_bounds covered (s.origin f) (s.first f+k)).2
  dsimp only [Span.Fit,Span.address,Span.first,Span.origin,Span.length] at room guard ⊢
  rw [view,cursor,origin]
  rw [cursor,origin] at room
  exact ⟨guard.1,Nat.le_trans room guard.2⟩

private theorem Body.single (b : Body) (selected : b.singleStore? = some (s,v)) :
    (s,v) ∈ b.fields := by
  unfold singleStore? at selected
  generalize b.fields = arr at selected ⊢
  obtain ⟨_ | ⟨a, _ | ⟨b, rest⟩⟩⟩ := arr
  · contradiction
  · have same : a = (s,v) := Option.some.inj selected
    simp [same]
  · contradiction

private theorem Plan.transferred (plan : Plan p) (selected : plan.transfer = some t) :
    .read t.source ∈ plan.body.terms ∧ (∃ v, (t.destination,v) ∈ plan.body.fields) ∧
    t.source.layout = t.destination.layout ∧ t.source.contiguous ∧ t.destination.contiguous := by
  rw [plan.transfer_eq] at selected
  unfold Body.transfer? at selected
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at selected
  obtain ⟨_,_,_,selected,_,_,rfl⟩ := selected
  unfold Body.copiedFields? at selected
  simp only [Option.bind_eq_bind,Option.bind_eq_some] at selected
  obtain ⟨⟨dst,value⟩,store,check⟩ := selected
  cases value <;> try contradiction
  rename_i idx
  simp only [Option.bind_eq_some] at check
  obtain ⟨term,read,check⟩ := check
  cases term <;> try contradiction
  rename_i src
  simp only [Option.bind_eq_some,Option.pure_def,Option.some.injEq] at check
  obtain ⟨_,fit,_,_,rfl⟩ := check
  simp only [guard] at fit
  split at fit <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨Array.mem_iff_getElem?.mpr ⟨_,read⟩,⟨_,plan.body.single store⟩,same_layout ok.1.1.2,ok.1.2,ok.2⟩

private theorem Span.block (s : Span) (contig : s.contiguous) (count : 0 < width)
    (last : s.Fit f (k + (width - 1))) :
    s.address f k + width * s.layout.bytes ≤ s.length f := by
  simp only [Span.contiguous,Bool.and_eq_true,beq_iff_eq] at contig
  have end_ := last.2
  simp only [Span.address,Span.indexAt,contig.1,contig.2,Nat.div_one,Nat.mul_add] at end_ ⊢
  rw [show width = width-1+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_comm (width-1)]
  omega

/-- A packed load or store occupies the full interval starting at the
    current group, even when earlier groups advanced the cursor. -/
theorem Plan.block_bound (plan : Plan p) (contig : s.contiguous)
    (issued : Term.read s ∈ plan.body.terms ∨ ∃ v, (s,v) ∈ plan.body.fields)
    (count : 0 < width) (active : k + width ≤ plan.clipped f n) :
    s.address f k + width * s.layout.bytes ≤ s.length f := by
  apply s.block contig count
  have inside : k + (width-1) < plan.clipped f n := by omega
  rcases issued with read | ⟨_,write⟩
  · exact plan.read_bound read inside
  · exact plan.store_bound write inside

/-- The ordered copy uses the source width on both sides and leaves
    one fitted iteration to the scalar header. -/
theorem Plan.transfer_bound (plan : Plan p) (selected : plan.transfer = some t)
    (take : 1 < plan.clipped f n) :
    let bytes := (plan.clipped f n - 1) * t.source.layout.bytes
    t.source.address f 0 + bytes ≤ t.source.length f ∧
    t.destination.address f 0 + bytes ≤ t.destination.length f := by
  obtain ⟨read,write,width,src,dst⟩ := plan.transferred selected
  have count : 0 < plan.clipped f n - 1 := by omega
  have active : 0 + (plan.clipped f n - 1) ≤ plan.clipped f n := by omega
  refine ⟨plan.block_bound src (.inl read) count active,?_⟩
  rw [width]
  exact plan.block_bound dst (.inr write) count active

/-- Unsigned address evaluation after any number of completed lanes.
    The optional base and descriptor are kept from the preflight. -/
theorem Span.Fit.unsigned {s : Span} {f : Preflight} {done lane : Nat}
    (ok : s.Fit f (done + lane)) :
    let cursor := f.word s.cursor + done.toUInt64 + lane.toUInt64
    let term := cursor / s.divisor.toUInt64 * s.scale.toUInt64
    let index := (s.base.map f.origin).getD 0 + term + s.offset.toUInt64
    index.toNat = s.address f (done+lane) ∧ index.toNat + s.layout.bytes ≤ s.length f := by
  obtain ⟨progress,space⟩ := ok
  have size : s.length f < 2^64 := (f.extent s.view).toNat_lt
  have div_ : s.divisor < 2^64 := s.divisorFits.2
  have scale : s.scale < 2^64 := s.scaleFits.2
  let cursor := s.first f + (done + lane)
  have reached : (f.word s.cursor + done.toUInt64 + lane.toUInt64).toNat = cursor := by
    change s.first f + (done+lane) < 2^64 at progress
    simp only [cursor,first] at progress ⊢
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat']
    omega
  let term := cursor/s.divisor*s.scale
  have covered : s.address f (done + lane) = ((s.base.map f.origin).getD 0).toNat + term + s.offset := by
    simp only [address,indexAt,origin,cursor,term,Nat.mul_comm s.scale]
    omega
  simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_div,reached,
    UInt64.toNat_ofNat',Nat.mod_eq_of_lt div_,Nat.mod_eq_of_lt scale]
  rw [covered] at space ⊢
  unfold term at space ⊢
  omega

end Vive.Core.Loops.Lanes
