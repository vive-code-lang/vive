import Vive.Values.Optimize.RecordValidation

namespace Vive.Values.RecordValidation

/-- Copying a relative address and adding another literal records the same
    machine word, including when the intermediate addition wraps. -/
theorem offset_add (start : UInt64) (offset delta : Nat) :
    (start + UInt64.ofNat offset) + UInt64.ofNat delta = start + UInt64.ofNat (offset + delta) := by
  rw [UInt64.ofNat_add,UInt64.add_assoc]

/-- A checked fitted-row copy reads exactly the declared width at its
    recorded offset, wholly inside the actual immutable byte view. -/
theorem FittedRow.read_fits {cursor last dst index offset failure start bytes : Nat} {layout : ByteLayout}
    (row : FittedRow cursor last) (member : RowOp.read dst index offset layout failure ∈ row.ops)
    (room : start + last ≤ bytes) : start + offset + layout.bytes ≤ bytes := by
  have field := row.within _ member _ _ rfl
  omega

/-- The word index used by the source and the byte offset used by native
    code denote the same natural address for each admitted field. -/
theorem FittedRow.read_address {cursor last dst index offset failure start bytes : Nat} {layout : ByteLayout}
    (row : FittedRow cursor last) (member : RowOp.read dst index offset layout failure ∈ row.ops)
    (room : start + last ≤ bytes) (bound : bytes < 2^64) :
    (UInt64.ofNat start + UInt64.ofNat offset).toNat = start + offset := by
  rw [← UInt64.ofNat_add]
  apply UInt64.toNat_ofNat_of_lt'
  have := row.read_fits member room
  change start + offset < 2^64
  omega

/-- Number of row starts whose farthest field is within the visible suffix. -/
def fittedRows (bytes stride extent : Nat) :=
  if bytes < extent then 0 else (bytes - extent) / stride + 1

theorem row_fits {j bytes stride extent : Nat} (positive : 0 < stride) :
    j < fittedRows bytes stride extent ↔ j * stride + extent ≤ bytes := by
  by_cases short : bytes < extent
  · simp [fittedRows,short]; omega
  · simp only [fittedRows,if_neg short,Nat.lt_succ_iff,Nat.le_div_iff_mul_le positive]
    omega

theorem before_limit {j distance stride : Nat} (ordered : 0 < distance) (positive : 0 < stride) :
    j < (distance - 1) / stride + 1 ↔ j * stride < distance := by
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le positive]
  omega

/-- Replaying the earlier of the last visited and last fitted records keeps
    the new cursor within both bounds. Every skipped record also fits. -/
theorem replay_prefix {distance bytes stride extent j : Nat} (ordered : 0 < distance)
    (positive : 0 < stride) (room : extent ≤ bytes)
    (inside : j ≤ min ((distance - 1) / stride) ((bytes - extent) / stride)) :
    j * stride < distance ∧ j * stride + extent ≤ bytes := by
  have visit := (Nat.le_div_iff_mul_le positive).mp (Nat.le_trans inside (Nat.min_le_left _ _))
  have fit := (Nat.le_div_iff_mul_le positive).mp (Nat.le_trans inside (Nat.min_le_right _ _))
  omega

/-- The last visited row begins below the bound and advances to or beyond
    it. All operations use natural sizes before lowering to word arithmetic. -/
theorem final_visit {distance stride : Nat} (ordered : 0 < distance) (positive : 0 < stride) :
    let skip := ((distance - 1) / stride) * stride
    skip < distance ∧ distance ≤ skip + stride := by
  have parts := Nat.mod_add_div (distance - 1) stride
  rw [Nat.mul_comm stride] at parts
  have remainder := Nat.mod_lt (distance - 1) positive
  dsimp
  omega

/-- A stable success can compare the distance to the start after the last
    fitted row. Only the fitted byte count needs to be rounded. -/
theorem fits_from_last {distance room stride : Nat} (ordered : 0 < distance) (positive : 0 < stride) :
    (distance - 1) / stride ≤ room / stride ↔ distance ≤ (room / stride) * stride + stride := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul positive,Nat.succ_mul]
  omega

/-- When both endpoints need their original state, round the smaller byte
    offset once to find the earlier of the two final row starts. -/
theorem earlier_row (left right stride : Nat) (positive : 0 < stride) :
    min left right / stride = min (left / stride) (right / stride) := by
  have monotone {a b : Nat} (h : a ≤ b) : a / stride ≤ b / stride :=
    (Nat.le_div_iff_mul_le positive).mpr (Nat.le_trans (Nat.div_mul_le_self a stride) h)
  rcases Nat.le_total left right with h | h
  · rw [Nat.min_eq_left h,Nat.min_eq_left (monotone h)]
  · rw [Nat.min_eq_right h,Nat.min_eq_right (monotone h)]

/-- Rounding down a Rust slice offset leaves room in a machine word for
    one more admitted stride, even when the caller supplies a larger bound. -/
theorem next_fitted_fits {room stride : Nat} (slice : room < 2^63) (step : stride < 2^63) :
    (room / stride) * stride + stride < 2^64 := by
  have := Nat.div_mul_le_self room stride
  omega

/-- The bulk result succeeds exactly when every row the source visits fits. -/
theorem all_fit {distance bytes stride extent : Nat} (ordered : 0 < distance) (positive : 0 < stride) :
    (distance - 1) / stride + 1 ≤ fittedRows bytes stride extent ↔
      ∀ j, j * stride < distance → j * stride + extent ≤ bytes := by
  constructor
  · intro h j inside
    exact (row_fits positive).mp (Nat.lt_of_lt_of_le ((before_limit ordered positive).mpr inside) h)
  · intro h
    by_cases enough : (distance - 1) / stride + 1 ≤ fittedRows bytes stride extent
    · exact enough
    exfalso
    have inside := (before_limit ordered positive).mp (Nat.lt_of_not_ge enough)
    exact Nat.lt_irrefl _ ((row_fits positive).mpr (h _ inside))

/-- When the byte limit is the slice length, the last partial row only needs
    to include its farthest field. Padding after that field can be absent. -/
theorem same_limit {distance stride extent : Nat} (positive : 0 < stride) (packed : extent ≤ stride) :
    (∀ j, j * stride < distance → j * stride + extent ≤ distance) ↔
      distance % stride = 0 ∨ extent ≤ distance % stride := by
  have split : distance % stride + (distance / stride) * stride = distance := by
    simpa [Nat.mul_comm] using Nat.mod_add_div distance stride
  have small := Nat.mod_lt distance positive
  constructor
  · intro fits
    by_cases full : distance % stride = 0
    · exact Or.inl full
    · have last := fits (distance / stride) (by omega)
      exact Or.inr (by omega)
  · intro fit j inside
    by_cases early : j < distance / stride
    · have next := Nat.mul_le_mul_right stride (show j + 1 ≤ distance / stride by omega)
      rw [Nat.add_mul,Nat.one_mul] at next
      omega
    · have last : j = distance / stride := by
        by_cases same : j = distance / stride
        · exact same
        have over := Nat.mul_le_mul_right stride (show distance / stride + 1 ≤ j by omega)
        rw [Nat.add_mul,Nat.one_mul] at over
        omega
      subst j
      omega

/-- Every successful lap starts at a checked byte of a Rust slice. All
    cursor additions within the lap fit in the machine word. -/
theorem cursor_fits {pos bytes stride offset : Nat} (readable : pos < bytes)
    (slice : bytes < 2^63) (step : stride < 2^63) (within : offset ≤ stride) :
    pos + offset < 2^64 := by omega

theorem Plan.cursor_fits (plan : Plan) {pos bytes offset : Nat} (readable : pos < bytes)
    (slice : bytes < 2^63) (within : offset ≤ plan.stride) : pos + offset < 2^64 :=
  RecordValidation.cursor_fits readable slice plan.bounded.2.1 within

/-- A field address can lie beyond the stride when successive rows overlap. -/
theorem Plan.field_address_fits (plan : Plan) {pos bytes offset : Nat} (readable : pos < bytes)
    (slice : bytes < 2^63) (field : offset ≤ plan.extent) : pos + offset < 2^64 :=
  RecordValidation.cursor_fits readable slice plan.bounded.2.2 field

end Vive.Values.RecordValidation
