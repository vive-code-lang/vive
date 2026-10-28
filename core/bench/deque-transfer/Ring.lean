import Vive.Values.Reference.Operations
import Init.Data.Nat.Bitwise.Lemmas

namespace Vive.Std.DequeTransfer
open Vive.Values Vive.Values.Reference

private def physical (cap head offset : Nat) : Nat :=
  if head + offset < cap then head + offset else head + offset - cap

private theorem physical_mod (valid : head < cap) (bounded : offset < cap) :
    physical cap head offset = (head + offset) % cap := by
  unfold physical
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The mask used for each endpoint is exactly its ring coordinate. -/
theorem masked_position (head offset bits : Nat) (valid : head < 2^bits)
    (bounded : offset < 2^bits) :
    (head + offset) &&& (2^bits - 1) = physical (2^bits) head offset := by
  rw [Nat.and_two_pow_sub_one_eq_mod, physical_mod valid bounded]

private def newHead (cap next head len : Nat) : Nat :=
  if len ≤ cap - head ∨ len - (cap - head) ≤ cap - head then head
  else head + (next - cap)

private def relocated (cap next head len pos : Nat) : Nat :=
  if len ≤ cap - head then pos
  else if len - (cap - head) ≤ cap - head then
    if pos < len - (cap - head) then cap + pos else pos
  else if head ≤ pos then pos + (next - cap) else pos

/-- Raising the wrapped prefix or suffix puts every resident at the unchanged
    logical offset. An unwrapped interval needs no moves. -/
theorem growth_preserves_position (valid : head < cap) (room : len ≤ cap)
    (grow : 2 * cap ≤ next) (resident : i < len) :
    relocated cap next head len (physical cap head i) =
      physical next (newHead cap next head len) i := by
  unfold relocated physical newHead
  repeat' split
  all_goals omega

/-- Each element of the chosen smaller run goes to a distinct, newly vacant
    slot. The other residents need not be taken or reinserted. -/
theorem moved_into_new_storage (valid : head < cap) (room : len ≤ cap)
    (grow : 2 * cap ≤ next) (resident : i < len)
    (changed : relocated cap next head len (physical cap head i) ≠ physical cap head i) :
    cap ≤ relocated cap next head len (physical cap head i) ∧
      relocated cap next head len (physical cap head i) < next := by
  unfold relocated physical at *
  repeat' first | split at changed | split
  all_goals omega

private theorem position_injective (x : i < cap) (y : j < cap)
    (same : physical cap head i = physical cap head j) : i = j := by
  unfold physical at same
  repeat' split at same
  all_goals omega

/-- A transfer of successive slots cannot revisit a source or destination
    before its full ring has been traversed. -/
theorem no_repeated_slot (fits : start + count ≤ cap)
    (x : i < count) (y : j < count)
    (same : physical cap head (start+i) = physical cap head (start+j)) : i = j := by
  have eq := position_injective (head := head) (by omega : start+i < cap) (by omega : start+j < cap) same
  omega

/-- A ring of length used has no resident in the succeeding reserved run.
    Earlier transfers cannot occupy a later target, by no_repeated_slot. -/
theorem target_is_vacant (room : used + count ≤ cap) (offset : i < count) :
    ¬ ∃ j, j < used ∧ physical cap head j = physical cap head (used+i) := by
  rintro ⟨j, hj, same⟩
  have eq := position_injective (head := head) (by omega : j < cap)
    (by omega : used+i < cap) same
  omega

/-- Every selected source index denotes an original resident. -/
theorem source_is_resident (inside : start + count ≤ len) (offset : i < count) :
    ∃ j, j < len ∧ physical cap head j = physical cap head (start+i) := by
  exact ⟨start+i, by omega, rfl⟩

/-- The relocated live slots remain pairwise distinct, including when the
    shorter suffix is lifted to the high end of a more-than-doubled ring. -/
theorem grown_slots_distinct (valid : head < cap) (room : len ≤ cap)
    (grow : 2 * cap ≤ next) (left : i < len) (right : j < len)
    (same : relocated cap next head len (physical cap head i) =
       relocated cap next head len (physical cap head j)) : i = j := by
  rw [growth_preserves_position valid room grow left,
      growth_preserves_position valid room grow right] at same
  exact position_injective (by omega) (by omega) same

/-- A representable power-of-two ring has room for the unmasked sum used
    by the transfer loop, including the end position of an empty range. -/
theorem index_sum_fits_word (valid : head < cap) (offset : index ≤ cap)
    (capacity_bound : cap ≤ 2^63) : head + index < 2^64 := by omega

/-- The actual Reference move within the grown ring preserves occupancy count
    and allocator memory. Only the two indicated cells change. -/
theorem move_within (cells : Array (Option Value)) (n : Nat) (i j : UInt64)
    (item : Value) (occupied : cells[i.toNat]? = some (some item)) (vacant : cells[j.toNat]? = some none) :
    runOp policy #[some (.indexed n cells)] mem (.smove 0 (.lit i) 0 (.lit j)) =
      .ok ⟨true, #[some (.indexed n ((cells.set! i.toNat none).set! j.toNat (some item)))], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, occupied, vacant, bind, Except.bind, pure, Except.pure]

/-- Between rings the same Value leaves its old cell, enters the reserved
    cell and transfers one unit of occupancy with no allocation. -/
theorem move_between (src dst : Array (Option Value)) (n m : Nat) (i j : UInt64)
    (item : Value) (occupied : src[i.toNat]? = some (some item)) (vacant : dst[j.toNat]? = some none) :
    runOp policy #[some (.indexed n src), some (.indexed m dst)] mem (.smove 0 (.lit i) 1 (.lit j)) =
      .ok ⟨true, #[some (.indexed (n-1) (src.set! i.toNat none)),
        some (.indexed (m+1) (dst.set! j.toNat (some item)))], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, occupied, vacant, bind, Except.bind, pure, Except.pure]

private structure Prefix (cells original : Array α) (idx : Nat → Nat)
    (before after : Nat → α) (count moved : Nat) : Prop where
  selected : ∀ i, i < count → cells[idx i]? = some (if i < moved then after i else before i)
  outside : ∀ j, (∀ i, i < moved → j ≠ idx i) → cells[j]? = original[j]?

private theorem Prefix.start {cells : Array α} {idx : Nat → Nat} {before after : Nat → α}
    (present : ∀ i, i < count → cells[idx i]? = some (before i)) :
    Prefix cells cells idx before after count 0 := by
  exact ⟨fun i hi => by simpa using present i hi, fun _ _ => rfl⟩

private theorem Prefix.advance (p : Prefix cells original idx before after count k) (live : k < count)
    (unique : ∀ i j, i < count → j < count → idx i = idx j → i = j) :
    Prefix (cells.set! (idx k) (after k)) original idx before after count (k+1) := by
  constructor
  · intro i hi
    by_cases same : i = k
    · subst i
      have bound : idx k < cells.size := by
        by_cases inside : idx k < cells.size
        · exact inside
        · have h := p.selected k live
          rw [getElem?_neg cells (idx k) inside] at h
          contradiction
      simp [Array.set!_eq_setIfInBounds, bound]
    · have different : idx k ≠ idx i := fun equal => same (unique k i live hi equal).symm
      have prior : i < k + 1 ↔ i < k := by omega
      simp [Array.set!_eq_setIfInBounds, different, p.selected i hi, prior]
  · intro j unaffected
    have different : idx k ≠ j := (unaffected k (by omega)).symm
    simp [Array.set!_eq_setIfInBounds, different, p.outside j (fun i hi => unaffected i (by omega))]

/-- Execute the actual checked Reference moves in the source loop's order. -/
def runTransfers (policy : RunPolicy) (mem : Memory) (start : Slots)
    (source target : Nat → UInt64) : Nat → Result Effect
  | 0 => .ok ⟨true, start, mem⟩
  | k+1 => do
    let prev ← runTransfers policy mem start source target k
    if !prev.ok then return prev
    runOp policy prev.slots prev.mem (.smove 0 (.lit (source k)) 1 (.lit (target k)))

/-- Across the whole run, each original payload changes rings exactly once.
    The remaining source cells, unrelated destination cells and allocator state
    are unchanged. no_repeated_slot supplies the two injectivity premises
    for an append or a bounded suffix of a power-of-two ring. -/
private theorem transfer_prefix (src dst : Array (Option Value)) (n m count : Nat)
    (source target : Nat → UInt64) (item : Nat → Value)
    (occupied : ∀ i, i < count → src[(source i).toNat]? = some (some (item i)))
    (vacant : ∀ i, i < count → dst[(target i).toNat]? = some none)
    (si : ∀ i j, i < count → j < count → (source i).toNat = (source j).toNat → i = j)
    (ti : ∀ i j, i < count → j < count → (target i).toNat = (target j).toNat → i = j)
    (k : Nat) (within : k ≤ count) :
    ∃ s t, runTransfers policy mem #[some (.indexed n src), some (.indexed m dst)] source target k =
        .ok ⟨true, #[some (.indexed (n-k) s), some (.indexed (m+k) t)], mem⟩ ∧
      Prefix s src (fun i => (source i).toNat) (fun i => some (item i)) (fun _ => none) count k ∧
      Prefix t dst (fun i => (target i).toNat) (fun _ => none) (fun i => some (item i)) count k := by
  induction k with
  | zero =>
    exact ⟨src, dst, rfl, Prefix.start occupied, Prefix.start vacant⟩
  | succ k ih =>
    obtain ⟨s, t, result, left, right⟩ := ih (by omega)
    have live : k < count := by omega
    have occupied' : s[(source k).toNat]? = some (some (item k)) := by simpa using left.selected k live
    have vacant' : t[(target k).toNat]? = some none := by simpa using right.selected k live
    refine ⟨_, _, ?_, left.advance live si, right.advance live ti⟩
    simp only [runTransfers, result, bind, Except.bind]
    simpa [Nat.sub_sub, Nat.add_assoc] using
      (move_between (policy := policy) (mem := mem) s t (n-k) (m+k) (source k) (target k) (item k) occupied' vacant')

/-- The completed Reference run empties exactly the bounded source cells and
    fills exactly the selected vacant cells with the original values in order. -/
theorem transfer_all (src dst : Array (Option Value)) (n m count : Nat)
    (source target : Nat → UInt64) (item : Nat → Value)
    (occupied : ∀ i, i < count → src[(source i).toNat]? = some (some (item i)))
    (vacant : ∀ i, i < count → dst[(target i).toNat]? = some none)
    (si : ∀ i j, i < count → j < count → (source i).toNat = (source j).toNat → i = j)
    (ti : ∀ i j, i < count → j < count → (target i).toNat = (target j).toNat → i = j) :
    ∃ s t, runTransfers policy mem #[some (.indexed n src), some (.indexed m dst)] source target count =
        .ok ⟨true, #[some (.indexed (n-count) s), some (.indexed (m+count) t)], mem⟩ ∧
      (∀ i, i < count → s[(source i).toNat]? = some none ∧ t[(target i).toNat]? = some (some (item i))) ∧
      (∀ j, (∀ i, i < count → j ≠ (source i).toNat) → s[j]? = src[j]?) ∧
      (∀ j, (∀ i, i < count → j ≠ (target i).toNat) → t[j]? = dst[j]?) := by
  obtain ⟨s, t, ran, left, right⟩ := transfer_prefix (policy := policy) (mem := mem)
    src dst n m count source target item occupied vacant si ti count (Nat.le_refl _)
  refine ⟨s, t, ran, ?_, left.outside, right.outside⟩
  intro i hi
  exact ⟨by simpa [hi] using left.selected i hi, by simpa [hi] using right.selected i hi⟩

end Vive.Std.DequeTransfer
