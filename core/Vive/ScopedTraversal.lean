import Vive.Memory.Events

namespace Vive.ScopedTraversal

open Memory

/-- A mutable traversal borrows the caller's span until both children join.
Each callback receives its logical index and a write loan for that single cell. -/
structure Plan where
  input : Mode
  writable : input = .write

def check : Mode → Option Plan
  | .write => some ⟨.write, rfl⟩
  | .read => none

theorem read_rejected : check .read = none := rfl

/-- These operations are shared by the natural-number model and the emitter. -/
def cutWith (half : α → α) (mul : α → α → α) (chunks width : α) : α :=
  mul (half chunks) width

def indexWith (add : α → α → α) (base offset : α) : α := add base offset

def chunkCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, width => n / width + 1

/-- The mathematical value of `len.div_ceil(width)`, including the empty slice. -/
theorem chunkCount_le_iff (positive : 0 < width) :
    chunkCount n width ≤ k ↔ n ≤ k * width := by
  cases n with
  | zero => simp [chunkCount]
  | succ n => exact Nat.div_lt_iff_lt_mul positive

def cut (n width : Nat) := cutWith (· / 2) (· * ·) (chunkCount n width) width

theorem cut_inside (positive : 0 < width) (split : 2 ≤ chunkCount n width) :
    0 < cut n width ∧ cut n width < n := by
  let k := chunkCount n width
  have two : 2 ≤ k := split
  have fewer : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
  change 0 < (k / 2) * width ∧ (k / 2) * width < n
  refine ⟨Nat.mul_pos (by omega) positive, Nat.lt_of_not_le ?_⟩
  exact fun covers => (Nat.not_le_of_gt fewer) ((chunkCount_le_iff positive).mpr covers)

def subspan (s : Span α) (offset count : Nat) : Span α :=
  ⟨s.alloc, s.start + offset, count⟩

/-- The two slices that `split_at_mut` hands to the scoped children. -/
theorem Plan.split_safe (plan : Plan) (s : Span) (positive : 0 < width)
    (split : 2 ≤ chunkCount s.len width) :
    let mid := cut s.len width
    let left := subspan s 0 mid
    let right := subspan s mid (s.len - mid)
    s.split? mid = some (left, right) ∧
      (⟨left, .write⟩ : Loan).reborrow ⟨s, plan.input⟩ ∧
      (⟨right, .write⟩ : Loan).reborrow ⟨s, plan.input⟩ ∧
      left.disjoint right ∧ left.len + right.len = s.len := by
  dsimp only
  have inside := Nat.le_of_lt (cut_inside positive split).2
  have divided : s.split? (cut s.len width) =
      some (subspan s 0 (cut s.len width), subspan s (cut s.len width) (s.len - cut s.len width)) := by
    simp [Span.split?, subspan, inside]
  obtain ⟨left, right, disjoint, lengths⟩ := Span.split?_sound divided
  exact ⟨divided, ⟨left, Or.inl plan.writable⟩, ⟨right, Or.inl plan.writable⟩, disjoint, lengths⟩

def Plan.element (_ : Plan) (s : Span α) (i : Nat) : Loan α := ⟨subspan s i 1, .write⟩

/-- The child indexes a subslice locally. The visit receives the corresponding
index in the original input, including when a whole subtree runs serially. -/
theorem Plan.element_index (plan : Plan) (s : Span α) (base n offset : Nat) :
    plan.element (subspan s base n) offset =
      plan.element s (indexWith Nat.add base offset) := by
  simp [Plan.element, subspan, indexWith, Nat.add_assoc]

theorem Plan.element_reborrow (plan : Plan) (s : Span α) (hi : i < s.len) :
    (plan.element s i).reborrow ⟨s, plan.input⟩ := by
  refine ⟨⟨rfl, ?_, ?_⟩, Or.inl plan.writable⟩ <;>
    simp only [Plan.element, subspan] <;> omega

/-- An opaque visitor can have other host effects. These guarantees concern
events through the supplied mutable reference. The host supplies a live,
exclusively borrowed slice and honors scoped reborrows and joins. -/
theorem Plan.event_safe (plan : Plan) (s : Span) (live : s.fits sizes)
    (hi : i < s.len) (through : (plan.element s i).covers event) (mem : Store) :
    step? sizes mem event = some (event.perform mem) :=
  event_noFault mem live (Loan.reborrow_covers (plan.element_reborrow s hi) through)

theorem Plan.separate_visits (plan : Plan) (s : Span) (different : i ≠ j)
    (left : (plan.element s i).covers e) (right : (plan.element s j).covers f) : ¬ e.races f := by
  apply compatible_noRace _ left right
  apply Or.inl
  simp only [Plan.element, subspan, Span.disjoint]
  omega

/-- Recorded callback indices. A serial leaf may be a small slice or the
fallback when a spawn is refused. A fork interleaves its two child traces. -/
inductive Visits (width : Nat) : Nat → Nat → List Nat → Prop where
  | serial (base n : Nat) :
    Visits width base n ((List.range n).map (indexWith Nat.add base))
  | fork (split : 2 ≤ chunkCount n width)
    (left : Visits width base (cut n width) xs)
    (right : Visits width (indexWith Nat.add base (cut n width)) (n - cut n width) ys)
    (schedule : Interleave xs ys zs) : Visits width base n zs

private theorem interleave_perm (h : Interleave xs ys zs) : zs.Perm (xs ++ ys) := by
  induction h with
  | nil => exact .nil
  | left h ih => exact ih.cons _
  | right h ih => exact (ih.cons _).trans List.perm_middle.symm

/-- Every completed traversal invokes the visitor exactly once at each index.
This includes every interleaving and every choice of serial fallback. -/
theorem Visits.exactCoverage (positive : 0 < width) (trace : Visits width base n xs) :
    xs.Perm (List.range' base n) := by
  induction trace with
  | serial => rw [List.range'_eq_map_range]; exact .refl _
  | fork split _ _ schedule left right =>
    have bounds := Nat.le_of_lt (cut_inside positive split).2
    have perm := (interleave_perm schedule).trans (left.append right)
    simpa only [indexWith, Nat.add_eq, List.range'_append_1, Nat.add_sub_of_le bounds] using perm

theorem Visits.exactly_once (positive : 0 < width) (trace : Visits width base n xs) :
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ base ≤ i ∧ i < base + n := by
  have coverage := trace.exactCoverage positive
  refine ⟨coverage.nodup_iff.mpr (List.nodup_range' ..), fun i => ?_⟩
  rw [coverage.mem_iff, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨offset, bound, rfl⟩; omega
  · intro bounds; exact ⟨i - base, by omega, by omega⟩

/-- Events through elements visited by opposite sides of a split cannot race. -/
theorem Visits.siblings_noRace (plan : Plan) (s : Span) (positive : 0 < width)
    (left : Visits width base (cut n width) xs)
    (right : Visits width (indexWith Nat.add base (cut n width)) (n - cut n width) ys)
    (first : i ∈ xs) (second : j ∈ ys)
    (a : (plan.element s i).covers e) (b : (plan.element s j).covers f) : ¬ e.races f := by
  have before := (((left.exactly_once positive).2 i).mp first).2
  have after := (((right.exactly_once positive).2 j).mp second).1
  change base + cut n width ≤ j at after
  exact plan.separate_visits s (by omega) a b

end Vive.ScopedTraversal
