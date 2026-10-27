import Vive.Values.ByteLayout
import Vive.Values.ByteRanges

/-! An admitted contiguous run of writable result words covers exactly their
    union. The ordinary pair checks still handle every other pointer layout. -/
namespace Vive.Values.ByteRanges
open Memory

structure ResultRun where
  first : UInt64
  count : Nat
  bytes : UInt64
  positive : 0 < count
  represented : byteExtent? (8*count) = some bytes
  accepted : valid ⟨first,bytes,.write⟩ = true

namespace ResultRun

def group (r : ResultRun) : View := ⟨r.first,r.bytes,.write⟩
def address (r : ResultRun) (i : Nat) : UInt64 := r.first + (8*i).toUInt64
def words (r : ResultRun) (backwards : Bool) :=
  let xs := (List.range r.count).map r.address
  if backwards then xs.reverse else xs

/-- The emitted address comparisons use machine-word addition. Once they all
    succeed, the original pointers are exactly this run, in the selected order. -/
theorem matched (r : ResultRun) (outs : List UInt64) (backwards : Bool)
    (length : outs.length = r.count)
    (hit : ∀ i (h : i < outs.length),
      (if backwards then outs.reverse else outs)[i]'(by split <;> simpa using h) = r.address i) :
    outs = r.words backwards := by
  have forward (xs : List UInt64) (len : xs.length = r.count)
      (positions : ∀ i (hi : i < xs.length), xs[i] = r.address i) : xs = r.words false := by
    apply List.ext_getElem
    · simpa [words] using len
    · intro i hi hj
      simpa [words] using positions i hi
  cases backwards with
  | false => exact forward outs length (by simpa using hit)
  | true =>
    have eq := forward outs.reverse (by simpa using length) (fun i hi => by simpa using hit i (by simpa using hi))
    simpa [words] using congrArg List.reverse eq

private theorem size_eq (r : ResultRun) : r.bytes.toNat = 8*r.count := by
  have h := r.represented
  unfold byteExtent? at h
  split at h
  · rename_i fits
    injection h with eq
    simp [← eq, Nat.mod_eq_of_lt fits]
  · contradiction

private theorem bounds (r : ResultRun) :
    0 < r.first.toNat ∧ r.first.toNat + 8*r.count ≤ UInt64.size := by
  obtain empty | ⟨nonzero,upper⟩ := (valid_iff _).mp r.accepted
  · change r.bytes = 0 at empty
    have := r.size_eq; rw [empty] at this
    have := r.positive
    simp at *; omega
  · change r.first ≠ 0 at nonzero
    have neq : r.first.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using nonzero
    exact ⟨Nat.pos_of_ne_zero neq,by simpa only [r.size_eq] using upper⟩

private theorem address_eq (r : ResultRun) (hi : i < r.count) :
    (r.address i).toNat = r.first.toNat + 8*i := by
  have bound := r.bounds.2
  have a : 8*i < UInt64.size := by omega
  have b : r.first.toNat + 8*i < UInt64.size := by omega
  simp [address,UInt64.toNat_add,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

private theorem word_valid (r : ResultRun) (hi : i < r.count) : valid (resultAt (r.address i)) = true := by
  have bound := r.bounds
  apply (valid_iff _).mpr
  right
  change r.address i ≠ 0 ∧ (r.address i).toNat + 8 ≤ UInt64.size
  rw [r.address_eq hi]
  refine ⟨fun eq => ?_,by omega⟩
  have := r.address_eq hi; rw [eq] at this; simp at this; omega

private def separate (v : View) (base size : Nat) :=
  v.size.toNat = 0 ∨ size = 0 ∨ v.base.toNat + v.size.toNat ≤ base ∨ base + size ≤ v.base.toNat

private theorem offset_separate (a b : View) (ha : valid a = true) (hb : valid b = true) :
    overlapOffset a b = false ↔ separate a b.base.toNat b.size.toNat := by
  rw [overlapOffset_eq ha hb,no_overlap_iff]
  simp [separate,View.loan,Span.disjoint]

private theorem partition (v : View) (base n : Nat) :
    separate v base (8*n) ↔ ∀ i < n, separate v (base+8*i) 8 := by
  induction n with
  | zero => simp [separate]
  | succ n ih =>
    have split : separate v base (8*(n+1)) ↔ separate v base (8*n) ∧ separate v (base+8*n) 8 := by
      unfold separate; omega
    rw [split,ih]
    constructor
    · intro ⟨xs,last⟩ i hi
      obtain eq | lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
      · simpa [eq] using last
      · exact xs i lt
    · intro all
      exact ⟨fun i hi => all i (by omega),all n (by omega)⟩

private theorem member (r : ResultRun) :
    w ∈ r.words backwards ↔ ∃ i < r.count, r.address i = w := by
  cases backwards <;> simp [words,List.mem_map]

private theorem cross (r : ResultRun) (hv : valid v = true) :
    overlapOffset v r.group = false ↔ ∀ w ∈ r.words backwards, overlapOffset v (resultAt w) = false := by
  rw [offset_separate v r.group hv r.accepted]
  change separate v r.first.toNat r.bytes.toNat ↔ _
  rw [r.size_eq,partition]
  constructor
  · intro all w mem
    obtain ⟨i,hi,rfl⟩ := r.member.mp mem
    exact (offset_separate _ _ hv (r.word_valid hi)).mpr (by simpa [resultAt,r.address_eq hi] using all i hi)
  · intro all i hi
    have test := all (r.address i) (r.member.mpr ⟨i,hi,rfl⟩)
    simpa [resultAt,r.address_eq hi] using (offset_separate _ _ hv (r.word_valid hi)).mp test

private theorem pair (r : ResultRun) (hi : i < r.count) (hj : j < r.count) (different : i ≠ j) :
    overlapOffset (resultAt (r.address i)) (resultAt (r.address j)) = false := by
  apply (offset_separate _ _ (r.word_valid hi) (r.word_valid hj)).mpr
  simp [separate,resultAt,r.address_eq hi,r.address_eq hj]; omega

private theorem outputRows (r : ResultRun) (backwards : Bool) :
    ∀ row ∈ guardRows (fun _ => true) (r.words backwards),
      valid (resultAt row.1) = true ∧ ∀ b ∈ row.2, overlapOffset (resultAt row.1) (resultAt b) = false := by
  apply (guardRows_iff (fun _ => true) (fun a => valid (resultAt a) = true)
    (fun a b => overlapOffset (resultAt a) (resultAt b) = false) (r.words backwards)).mpr
  constructor
  · intro w mem
    obtain ⟨i,hi,rfl⟩ := r.member.mp mem
    exact r.word_valid hi
  · cases backwards <;> simp only [words,Bool.false_eq_true,↓reduceIte,List.pairwise_reverse,List.pairwise_map]
    all_goals
      apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro i j hi hj lt _
      first
      | exact r.pair (List.mem_range.mp hi) (List.mem_range.mp hj) (by omega)
      | exact r.pair (List.mem_range.mp hj) (List.mem_range.mp hi) (by omega)

/-- The fast guard accepts exactly the layouts accepted by the ordinary C
    wrapper. Input validity, read sharing and exclusive-view checks all retain
    their original predicates. -/
theorem checks_iff (r : ResultRun) (view : α → View) (args : List α) (backwards : Bool) :
    (∀ row ∈ guardRows (fun a => (view a).mode == .write) args,
      (valid (view row.1) = true ∧ overlapOffset (view row.1) r.group = false) ∧
      ∀ b ∈ row.2, overlapOffset (view row.1) (view b) = false) ↔
      ExportChecks overlapOffset view args (r.words backwards) := by
  constructor
  · intro all
    refine ⟨r.outputRows _,fun row hr => ?_⟩
    obtain ⟨⟨ok,whole⟩,rest⟩ := all row hr
    exact ⟨⟨ok,(r.cross ok).mp whole⟩,rest⟩
  · intro all row hr
    obtain ⟨⟨ok,parts⟩,rest⟩ := all.2 row hr
    exact ⟨⟨ok,(r.cross ok).mpr parts⟩,rest⟩

end ResultRun
end Vive.Values.ByteRanges
