-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Core.IR.Object

namespace Vive.Core.Reference.ObjectCodec
open ObjectShape
/-- Member positions in declaration order. A fixed array uses
    equally spaced elements. A product uses its computed offsets. -/
def parts : ObjectShape → List (ObjectShape × Nat)
  | .scalar _ => []
  | .array n e => (List.range n).map fun i => (e, i * e.layout.size)
  | s@(.product _ fs) => fs.zip s.layout.offsets

def Ordered (lo hi : Nat) : List (ObjectShape × Nat) → Prop
  | [] => lo ≤ hi
  | (s, pos) :: rest => lo ≤ pos ∧ Ordered (pos + s.layout.size) hi rest

theorem Ordered.bound (h : Ordered lo hi ps) : lo ≤ hi := by
  induction ps generalizing lo with
  | nil => exact h
  | cons field tail ih => obtain ⟨_, next⟩ := h; have := ih next; omega

theorem Ordered.extend (h : Ordered lo hi ps) (more : hi ≤ last) : Ordered lo last ps := by
  induction ps generalizing lo with
  | nil => exact Nat.le_trans h more
  | cons field tail ih => exact ⟨h.1, ih h.2⟩

theorem Ordered.part (h : Ordered lo hi ps) (hit : (s, off) ∈ ps) : lo ≤ off ∧ off + s.layout.size ≤ hi := by
  induction ps generalizing lo with
  | nil => cases hit
  | cons field tail ih =>
    rcases List.mem_cons.mp hit with rfl | at_
    · exact ⟨h.1, h.2.bound⟩
    · have lower := h.1
      obtain ⟨next, end_⟩ := ih h.2 at_
      exact ⟨by omega, end_⟩

theorem round_up (n : Nat) (positive : 0 < a) : n ≤ roundUp n a := by
  have rem := Nat.mod_lt (n + a - 1) positive
  have eq := Nat.mod_add_div (n + a - 1) a
  unfold roundUp
  rw [Nat.mul_comm]
  omega

private theorem scalar (t : Ty) : 0 < (ObjectShape.scalar t).layout.alignment := by
  rw [ObjectShape.layout.eq_def]
  dsimp only
  split <;> try decide
  cases w : (t.intDomain?.getD .word).rep.width <;> simp [IntRep.bits, IR.WordWidth.bits, w]

/-- Positive declared product alignments suffice to construct a
    layout with nonoverlapping fields at every nesting depth. -/
def aligned : ObjectShape → Bool
  | .scalar _ => true
  | .array _ e => aligned e
  | .product a fs => a > 0 && fs.attach.all fun x => aligned x.val
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem x.property
    simp; omega

private theorem series (s : ObjectShape) (i n : Nat) :
    Ordered (i*s.layout.size) ((i+n)*s.layout.size) ((List.range' i n).map fun j => (s,j*s.layout.size)) := by
  induction n generalizing i with
  | zero => simp [List.range', Ordered]
  | succ n ih =>
    simp only [List.range', List.map_cons, Ordered, Nat.le_refl, true_and]
    simpa [Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih (i + 1)

private def place (l item : Layout) : Layout :=
  let pos := roundUp l.size item.alignment
  ⟨pos + item.size, max l.alignment item.alignment, pos :: l.offsets⟩

private theorem placed (rows : List α) (shape : α → ObjectShape) (initial : Layout)
    (positive : ∀ x ∈ rows, 0 < (shape x).layout.alignment) :
    let final := rows.foldl (fun l x => place l (shape x).layout) initial
    initial.alignment ≤ final.alignment ∧
      ∃ offsets, final.offsets.reverse = initial.offsets.reverse ++ offsets ∧
        Ordered initial.size final.size ((rows.map shape).zip offsets) := by
  induction rows generalizing initial with
  | nil => exact ⟨Nat.le_refl _, [], by simp, Nat.le_refl _⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨grow, offsets, pos, order⟩ := ih (place initial (shape x).layout) (fun _ m => positive _ (.tail _ m))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) grow, roundUp initial.size (shape x).layout.alignment :: offsets, ?_, ?_⟩
    · rw [pos]; simp [place]
    · exact ⟨round_up _ (positive x (.head _)), order⟩

private theorem product (a : Nat) (fs : List ObjectShape) (nonzero : 0 < a)
    (positive : ∀ x ∈ fs, 0 < x.layout.alignment) :
    0 < (ObjectShape.product a fs).layout.alignment ∧
      Ordered 0 (ObjectShape.product a fs).layout.size (parts (.product a fs)) := by
  let first : Layout := ⟨0, a, []⟩
  let l := fs.attach.foldl (fun row x => place row x.val.layout) first
  obtain ⟨grow, offsets, pos, order⟩ := placed fs.attach Subtype.val first (fun x _ => positive _ x.property)
  have nz : 0 < l.alignment := Nat.lt_of_lt_of_le nonzero grow
  have step : l.size ≤ roundUp (max 1 l.size) l.alignment := Nat.le_trans (Nat.le_max_right ..) (round_up _ nz)
  have position : l.offsets.reverse = offsets := pos
  rw [parts, ObjectShape.layout]
  change 0 < l.alignment ∧ Ordered 0 (roundUp (max 1 l.size) l.alignment) (fs.zip l.offsets.reverse)
  rw [position]
  refine ⟨nz, ?_⟩
  simpa [first] using order.extend step

/-- The actual layout computed by `ObjectShape.layout` places every
    member beyond the previous endpoint and inside the parent. -/
theorem geometry {shape : ObjectShape} (valid : aligned shape) :
    0 < shape.layout.alignment ∧ Ordered 0 shape.layout.size (parts shape) := by
  cases eq : shape with
  | scalar t => exact ⟨scalar t, Nat.zero_le _⟩
  | array n e =>
    rw [eq,aligned] at valid
    have elem := geometry valid
    rw [parts, ObjectShape.layout]
    exact ⟨elem.1, by simpa [List.range_eq_range'] using series e 0 n⟩
  | product a fs =>
    rw [eq,aligned, Bool.and_eq_true] at valid
    apply product a fs (of_decide_eq_true valid.1)
    intro x hit
    exact (geometry (List.all_eq_true.mp valid.2 ⟨x, hit⟩ (by simp))).1
termination_by sizeOf shape
decreasing_by
  · simp [eq]; omega
  · have := List.sizeOf_lt_of_mem hit
    simp [eq]; omega

instance decideOrder (lo hi : Nat) : (ps : List (ObjectShape × Nat)) → Decidable (Ordered lo hi ps)
  | [] => inferInstanceAs (Decidable (lo ≤ hi))
  | (s,k)::ps =>
    letI := decideOrder (k+s.layout.size) hi ps
    inferInstanceAs (Decidable (lo ≤ k ∧ Ordered (k+s.layout.size) hi ps))

/-- Check the actual offsets at every product. Arrays use equally
    spaced elements, so checking the element once suffices. -/
def ordered : ObjectShape → Bool
  | .scalar _ => true
  | .array _ e => ordered e
  | s@(.product _ fs) =>
    let storage := s.layout
    decide (Ordered 0 storage.size (fs.zip storage.offsets)) && fs.attach.all fun x => ordered x.val
termination_by s => sizeOf s
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem x.property
    simp; omega

theorem ordered_parts (h : ordered s) : Ordered 0 s.layout.size (parts s) := by
  cases s with
  | scalar => exact Nat.zero_le _
  | array n e => rw [parts,ObjectShape.layout]; simpa [List.range_eq_range'] using series e 0 n
  | product => rw [ordered,Bool.and_eq_true] at h; exact of_decide_eq_true h.1

theorem aligned_ordered {s : ObjectShape} (ok : aligned s) : ordered s := by
  have order := (geometry ok).2
  cases s with
  | scalar => rw [ordered]
  | array => rw [ordered,aligned] at *; exact aligned_ordered ok
  | product =>
    rw [aligned,Bool.and_eq_true] at ok
    rw [ordered,Bool.and_eq_true]
    exact ⟨decide_eq_true order,List.all_eq_true.mpr fun child hit => aligned_ordered (List.all_eq_true.mp ok.2 child hit)⟩
termination_by sizeOf s
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem child.property
    simp_all; omega

end Vive.Core.Reference.ObjectCodec
