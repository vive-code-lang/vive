-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.AddressWord

/-! Host overlap checks for writers sorted by inclusive last byte. -/
namespace Vive.Core.ByteRanges.AddressWord
open Vive.Memory

def Range.firstByte (r : Range w) := r.bounds.1.toNat
def Range.lastByte (r : Range w) := r.bounds.2.toNat

/-- Empty ranges sort before live ranges and have a positive first byte too. -/
private theorem endpoints (hw : 0 < w) {a : Range w} (ok : a.opens = true) :
    0 < a.firstByte ∧ (a.lastByte = 0 ∨ a.firstByte ≤ a.lastByte) := by
  by_cases empty : a.bytes = 0#w
  · have := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    simp [Range.firstByte, Range.lastByte, Range.bounds, empty]
    omega
  · simp [Range.opens, empty, BitVec.le_def] at ok
    have pos : 0 < a.base.toNat := Nat.pos_of_ne_zero fun eq =>
      ok.1 (BitVec.eq_of_toNat_eq (by simpa using eq))
    simp [Range.firstByte, Range.lastByte, Range.bounds, empty, pos, ok.2]

private theorem disjoint_iff (hw : 0 < w) {a b : Range w}
    (oa : a.opens = true) (ob : b.opens = true) :
    a.span.disjoint b.span ↔ a.lastByte < b.firstByte ∨ b.lastByte < a.firstByte := by
  rw [← no_overlap_iff hw a b oa ob]
  simp [overlap, BitVec.le_def, Range.firstByte, Range.lastByte]
  omega

def Sorted (ws : List (Range w)) :=
  ws.Pairwise (fun a b => a.lastByte ≤ b.lastByte)

private def descending (a b : Range w) := decide (b.lastByte ≤ a.lastByte)

/-- The prefix is stored in reverse. Merging a singleton shifts predecessors
    while their last byte is strictly greater than the held writer's. -/
private def insertRev : List (Range w) → List (Range w)
  | [] => []
  | a :: xs => [a].merge (insertRev xs) descending

private theorem insertRev_spec (ws : List (Range w)) :
    (insertRev ws).Pairwise (fun a b => descending a b = true) ∧ (insertRev ws).Perm ws := by
  induction ws with
  | nil => simp [insertRev]
  | cons a xs ih =>
    refine ⟨List.sorted_merge ?_ ?_ [a] _ (by simp) ih.1,
      (List.merge_perm_append descending).trans (ih.2.cons a)⟩
    all_goals simp [descending]; omega

def insertionPass (ws : List (Range w)) := (insertRev ws.reverse).reverse

/-- A gapped move exchanges the held writer in the hole with its predecessor.
    The gap schedule may be arbitrary up to the final gap-one insertion pass. -/
inductive ShellSort : List (Range w) → List (Range w) → Prop where
  | finish (ws) : ShellSort ws (insertionPass ws)
  | shift {ws result : List (Range w)} (i gap : Nat) (left : gap ≤ i) (right : i < ws.length)
      (rest : ShellSort ((ws.set i ws[i-gap]).set (i-gap) ws[i]) result) : ShellSort ws result

theorem ShellSort.sorted_perm {ws result : List (Range w)} (sort : ShellSort ws result) :
    Sorted result ∧ result.Perm ws := by
  induction sort with
  | finish ws =>
    obtain ⟨ordered, perm⟩ := insertRev_spec ws.reverse
    exact ⟨by simpa [Sorted, insertionPass, List.pairwise_reverse, descending] using ordered,
      (List.reverse_perm _).trans (perm.trans (List.reverse_perm ws))⟩
  | shift i gap left right _ ih =>
    exact ⟨ih.1, ih.2.trans (List.set_set_perm right (by omega))⟩

private theorem Sorted.le {ws : List (Range w)} (hs : Sorted ws) {i j : Nat}
    (ij : i ≤ j) (hj : j < ws.length) : ws[i].lastByte ≤ ws[j].lastByte := by
  rcases Nat.eq_or_lt_of_le ij with rfl | lt
  · exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hs i j (by omega) hj lt

def Adjacent (ws : List (Range w)) :=
  ∀ i (_ : i+1 < ws.length), ws[i].lastByte < ws[i+1].firstByte

private theorem Adjacent.before {ws : List (Range w)} (adj : Adjacent ws) (hs : Sorted ws)
    {i j : Nat} (ij : i < j) (hj : j < ws.length) : ws[i].lastByte < ws[j].firstByte := by
  cases j with
  | zero => omega
  | succ k => exact Nat.lt_of_le_of_lt (hs.le (by omega) (by omega)) (adj k hj)

/-- An earlier writer ends no later than the immediate predecessor. -/
theorem adjacent_iff (hw : 0 < w) {ws : List (Range w)}
    (opened : ∀ a ∈ ws, a.opens = true) (hs : Sorted ws) :
    Adjacent ws ↔ ws.Pairwise (fun a b => a.span.disjoint b.span) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro adj i j hi hj ij
    exact (disjoint_iff hw (opened _ (List.getElem_mem hi)) (opened _ (List.getElem_mem hj))).mpr
      (.inl (adj.before hs ij hj))
  · intro pairs i hj
    have hi : i < ws.length := by omega
    have oa := opened _ (List.getElem_mem hi)
    have ob := opened _ (List.getElem_mem hj)
    have := (disjoint_iff hw oa ob).mp (pairs i (i+1) hi hj (by omega))
    have := hs.le (i := i) (j := i+1) (by omega) hj
    have := endpoints hw oa
    have := endpoints hw ob
    omega

/-- Both branches retain the rounded-up half of the search window. -/
def candidate (ws : List (Range w)) (key lo size : Nat) (h : lo+size ≤ ws.length) : Nat :=
  if more : 1 < size then
    let half := size / 2
    if ws[lo+half-1].lastByte < key then candidate ws key (lo+half) (size-half) (by omega)
    else candidate ws key lo (size-half) (by omega)
  else lo
termination_by size

/-- In a nonempty window binary search returns the lower bound, capped at
    the final index. Only that index can lie on either side of the key. -/
theorem candidate_spec {ws : List (Range w)} (hs : Sorted ws) (key lo size : Nat)
    (h : lo+size ≤ ws.length) (nonempty : 0 < size) :
    let k := candidate ws key lo size h
    lo ≤ k ∧ k < lo+size ∧
      ∀ i, lo ≤ i → ∀ (_ : i+1 < lo+size), (i < k ↔ ws[i].lastByte < key) := by
  fun_induction candidate ws key lo size h
  case case1 lo size h more half lt ih =>
    rw [candidate, dif_pos more, if_pos lt]
    obtain ⟨left, right, cut⟩ := ih (by omega)
    simp only [half] at left right
    refine ⟨by omega, by omega, fun i low high => ?_⟩
    by_cases earlier : i < lo+half
    · have := hs.le (i := i) (j := lo+half-1) (by omega) (by omega)
      omega
    · exact cut i (by omega) (by omega)
  case case2 lo size h more half ge ih =>
    rw [candidate, dif_pos more, if_neg ge]
    obtain ⟨left, right, cut⟩ := ih (by omega)
    simp only [half] at right
    refine ⟨left, by omega, fun i low high => ?_⟩
    by_cases earlier : i+1 < lo+(size-half)
    · exact cut i low earlier
    · have := hs.le (i := lo+half-1) (j := i) (by omega) (by omega)
      omega
  case case3 lo size h more =>
    rw [candidate, dif_neg more]
    exact ⟨Nat.le_refl _, by omega, fun _ _ _ => by omega⟩

def ReaderClear (ws : List (Range w)) (r : Range w) :=
  ∀ (_ : 0 < ws.length), r.firstByte ≤ ws[ws.length-1].lastByte →
    let k := candidate ws r.firstByte 0 ws.length (by omega)
    ∀ (_ : k < ws.length), r.lastByte < ws[k].firstByte

/-- If the final writer reaches the reader, the search finds the first
    writer that does. Every later writer starts beyond its last byte. -/
theorem readerClear_iff (hw : 0 < w) {ws : List (Range w)}
    (opened : ∀ a ∈ ws, a.opens = true) (hs : Sorted ws) (adj : Adjacent ws)
    {r : Range w} (hr : r.opens = true) :
    ReaderClear ws r ↔ ∀ a ∈ ws, a.span.disjoint r.span := by
  by_cases empty : ws = []
  · subst ws; simp [ReaderClear]
  have ne : 0 < ws.length := List.length_pos_iff.mpr empty
  let k := candidate ws r.firstByte 0 ws.length (by omega)
  obtain ⟨_, hk, cut⟩ := candidate_spec hs r.firstByte 0 ws.length (by omega) ne
  simp only [Nat.zero_add] at hk cut
  change k < ws.length at hk
  have reaches (last : r.firstByte ≤ ws[ws.length-1].lastByte) : r.firstByte ≤ ws[k].lastByte := by
    by_cases more : k+1 < ws.length
    · exact Nat.le_of_not_gt (fun lt => Nat.lt_irrefl k ((cut k (by omega) more).mpr lt))
    · simpa only [show k = ws.length-1 by omega] using last
  have ok := opened _ (List.getElem_mem hk)
  constructor
  · intro clear a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    apply (disjoint_iff hw (opened _ ha) hr).mpr
    by_cases last : r.firstByte ≤ ws[ws.length-1].lastByte
    · have before : r.lastByte < ws[k].firstByte := clear ne last hk
      rcases Nat.lt_trichotomy i k with earlier | same | later
      · exact .inl ((cut i (by omega) (by omega)).mp earlier)
      · subst i; exact .inr before
      · have := reaches last
        have := (endpoints hw hr).1
        have := (endpoints hw ok).2
        have := adj.before hs later hi
        exact .inr (by omega)
    · exact .inl (Nat.lt_of_le_of_lt (hs.le (by omega) (by omega)) (Nat.lt_of_not_ge last))
  · intro all _ last _ _
    have sep := (disjoint_iff hw ok hr).mp (all _ (List.getElem_mem hk))
    exact sep.resolve_left (Nat.not_lt.mpr (reaches last))

private theorem compatible_symm {a b : Loan} (h : a.compatible b) : b.compatible a := by
  simpa [Loan.compatible, Span.disjoint, or_comm, or_left_comm, or_assoc, and_comm, eq_comm] using h

/-- Sorting writers and separating readers may reorder loans but must preserve
    every occurrence. Reader/reader pairs need no check. -/
theorem sortedChecks_iff (hw : 0 < w) {ws rs : List (Range w)} {loans : List Loan}
    (ow : ∀ a ∈ ws, a.opens = true) (ors : ∀ r ∈ rs, r.opens = true)
    (hs : Sorted ws)
    (perm : (ws.map (·.loan .write) ++ rs.map (·.loan .read)).Perm loans) :
    (Adjacent ws ∧ ∀ r ∈ rs, ReaderClear ws r) ↔ loans.Pairwise Loan.compatible := by
  rw [← List.Perm.pairwise_iff compatible_symm perm]
  simp only [List.pairwise_append, List.pairwise_map, List.forall_mem_map, Range.loan,
    Loan.compatible, reduceCtorEq, false_and, and_self, or_false, or_true]
  rw [← adjacent_iff hw ow hs]
  constructor
  · rintro ⟨adj, clear⟩
    exact ⟨adj, List.pairwise_of_forall_mem_list (fun _ _ _ _ => trivial),
      fun a ha r hr => (readerClear_iff hw ow hs adj (ors r hr)).mp (clear r hr) a ha⟩
  · rintro ⟨adj, _, cross⟩
    exact ⟨adj, fun r hr => (readerClear_iff hw ow hs adj (ors r hr)).mpr (fun a ha => cross a ha r hr)⟩

def viewsWithMode (view : α → Range w) (mode : α → Mode) (args : List α) (m : Mode) :=
  (args.filter (fun a => mode a == m)).map view

private theorem partition_perm (view : α → Range w) (mode : α → Mode) (args : List α) :
    ((viewsWithMode view mode args .write).map (fun x => (x, Mode.write)) ++
     (viewsWithMode view mode args .read).map (fun x => (x, Mode.read))).Perm
      (args.map (fun x => (view x, mode x))) := by
  induction args with
  | nil => simp [viewsWithMode]
  | cons a xs ih =>
    cases h : mode a
    · simpa [viewsWithMode, h] using List.perm_middle.trans (ih.cons (view a, Mode.read))
    · simpa [viewsWithMode, h] using ih.cons (view a, Mode.write)

/-- Sorting output words and writable views, then searching once per reader,
    accepts exactly the layouts admitted by the original host guard rows. -/
theorem sortedChecks_iff_splitChecks (hw : 0 < w) {ws : List (Range w)}
    (view : α → Range w) (mode : α → Mode) (args : List α) (outs : List (BitVec w))
    (sort : ShellSort (outs.map wordAt ++ viewsWithMode view mode args .write) ws) :
    let rs := viewsWithMode view mode args .read
    (((∀ a ∈ ws, a.opens = true) ∧ (∀ r ∈ rs, r.opens = true)) ∧
      (Adjacent ws ∧ ∀ r ∈ rs, ReaderClear ws r)) ↔ splitChecks view mode args outs := by
  intro rs
  obtain ⟨hs, order⟩ := sort.sorted_perm
  have perm : (ws.map (fun x => (x, Mode.write)) ++ rs.map (fun x => (x, Mode.read))).Perm
      (outs.map (fun o => (wordAt o, Mode.write)) ++ args.map (fun a => (view a, mode a))) := by
    refine ((order.map _).append_right _).trans ?_
    simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc, rs] using
      (partition_perm view mode args).append_left (outs.map (fun o => (wordAt o, Mode.write)))
  have loans := perm.map (fun p => p.1.loan p.2)
  simp only [List.map_append, List.map_map, Function.comp_def] at loans
  have extents : ((∀ a ∈ ws, a.opens = true) ∧ (∀ r ∈ rs, r.opens = true)) ↔
      (∀ o ∈ outs, (wordAt o).fits) ∧ (∀ a ∈ args, (view a).fits) := by
    have same := forall_congr' fun p : Range w × Mode =>
      imp_congr (perm.mem_iff (a := p)) (Iff.rfl (a := p.1.opens = true))
    simpa only [List.forall_mem_append, List.forall_mem_map, opens_iff hw, Range.fits] using same
  rw [splitChecks_iff hw, ← and_assoc (a := ∀ o ∈ outs, (wordAt o).fits), ← extents]
  exact and_congr_right fun h => sortedChecks_iff hw h.1 h.2 hs loans

end Vive.Core.ByteRanges.AddressWord
