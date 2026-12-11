-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Windows

/-! Two sweeps find the same first conflict as searching each suffix in source order. -/
namespace Vive.Core.WindowSeparation

private abbrev Row := WindowActual × Nat

/-- A sweep has seen no conflict at an index below n iff each such row
    is compatible with its predecessors and the initial slot groups. -/
private theorem le_firstHit {rows : List Row}
    (order : rows.Pairwise (fun a b => sweepOrder backward a.1 b.1 = true)) (p : WindowIndex) (first n : Nat) :
    n ≤ firstHit backward p first rows ↔ n ≤ first ∧
      rows.Pairwise (fun a b => b.2 < n → a.1.compatible b.1) ∧
      ∀ b ∈ rows, b.2 < n → (p.getD b.1.slot .empty).accept b.1 backward := by
  induction rows generalizing p first with
  | nil => simp [firstHit]
  | cons a rest ih =>
    obtain ⟨a,i⟩ := a
    have step {b} (member : b ∈ rest) := insert_accept_iff p (List.rel_of_pairwise_cons order member)
    have bound (ok : Bool) : n ≤ (if ok then first else min i first) ↔ n ≤ first ∧ (i < n → ok) := by
      cases ok <;> simp [Nat.le_min,and_comm]
    rw [firstHit,ih order.of_cons,bound,List.pairwise_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨low,checked⟩,pairs,prior⟩
      have before {b} (m : b ∈ rest) (l : b.2 < n) := (step m).mp (prior b m l)
      exact ⟨low,⟨fun b m l => (before m l).2,pairs⟩,checked,fun b m l => (before m l).1⟩
    · rintro ⟨low,⟨compatible,pairs⟩,checked,prior⟩
      exact ⟨⟨low,checked⟩,pairs,fun b m l => (step m).mpr ⟨prior b m l,compatible b m l⟩⟩

private def cleanBefore (n : Nat) (a b : Row) : Prop :=
  a.2 < n ∨ b.2 < n → a.1.compatible b.1

private theorem cleanBefore_symm {n : Nat} {a b : Row} (h : cleanBefore n a b) : cleanBefore n b a :=
  fun low => compatible_symmetric (h low.symm)

private theorem le_both {rows : List Row} (order : rows.Pairwise (fun a b => startsLE a.1 b.1 = true))
    (first n : Nat) :
    n ≤ firstHit true {} (firstHit false {} first rows) rows.reverse ↔ n ≤ first ∧ rows.Pairwise (cleanBefore n) := by
  have back : rows.reverse.Pairwise (fun a b => sweepOrder true a.1 b.1 = true) := List.pairwise_reverse.mpr order
  rw [le_firstHit back,le_firstHit (backward := false) order,List.pairwise_reverse]
  constructor
  · rintro ⟨⟨low,fwd,_⟩,rev,_⟩
    refine ⟨low,(fwd.and rev).imp ?_⟩
    intro a b pair h
    exact h.elim (fun l => compatible_symmetric (pair.2 l)) pair.1
  · rintro ⟨low,pairs⟩
    refine ⟨⟨low,pairs.imp ?_,by simp [WindowGroup.accept]⟩,pairs.imp ?_,by simp [WindowGroup.accept]⟩
    · intro a b h l
      exact h (.inr l)
    · intro a b h l
      exact compatible_symmetric (h (.inl l))

/-- A conflict involving either endpoint below n is independent of sweep order. -/
private theorem le_firstIndex (xs : List WindowActual) (n : Nat) :
    n ≤ firstIndex xs ↔ n ≤ xs.length ∧ xs.zipIdx.Pairwise (cleanBefore n) := by
  unfold firstIndex
  split
  · have source := ordered_pairwise (xs := xs) (by assumption)
    rw [← List.zipIdx_map_fst 0 xs,List.pairwise_map] at source
    exact le_both source _ _
  · let cmp (a b : Row) := startsLE a.1 b.1
    have order := List.sorted_mergeSort (le := cmp) (fun a b c => startsLE_trans a.1 b.1 c.1)
      (fun a b => startsLE_total a.1 b.1) xs.zipIdx
    have perm := List.mergeSort_perm xs.zipIdx cmp
    rw [le_both order]
    exact and_congr_right fun _ => ⟨fun h => perm.pairwise h cleanBefore_symm,
      fun h => perm.symm.pairwise h cleanBefore_symm⟩

private def firstUnsafe : List WindowActual → Nat
  | [] => 0
  | a :: rest => if rest.all a.compatible then firstUnsafe rest + 1 else 0

private theorem le_firstUnsafe (xs : List WindowActual) (k n : Nat) :
    n ≤ k + firstUnsafe xs ↔ n ≤ k + xs.length ∧ (xs.zipIdx k).Pairwise (cleanBefore n) := by
  induction xs generalizing k with
  | nil => simp [firstUnsafe]
  | cons a rest ih =>
    rw [firstUnsafe,List.length_cons,List.zipIdx_cons,List.pairwise_cons]
    have head : (∀ b ∈ rest.zipIdx (k+1), cleanBefore n (a,k) b) ↔ (k < n → rest.all a.compatible) := by
      constructor
      · intro h low
        rw [List.all_eq_true,← List.zipIdx_map_fst (k+1) rest,List.forall_mem_map]
        exact fun b m => h b m (.inl low)
      · intro h b m early
        have lower := List.le_snd_of_mem_zipIdx m
        have low : k < n := early.elim id (Nat.lt_trans lower)
        exact List.all_eq_true.mp (h low) b.1 (List.fst_mem_of_mem_zipIdx m)
    rw [head,and_left_comm,Nat.add_succ k rest.length,← Nat.succ_add k rest.length,← ih]
    by_cases all : rest.all a.compatible <;> simp [all] <;> omega

private theorem firstIndex_eq (xs : List WindowActual) : firstIndex xs = firstUnsafe xs := by
  have eq (n : Nat) : n ≤ firstIndex xs ↔ n ≤ firstUnsafe xs := by
    rw [le_firstIndex]
    simpa using (le_firstUnsafe xs 0 n).symm
  exact Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))

/-- Visit each operand in source order and look for its first incompatible successor. -/
def firstPair : List WindowActual → Option (WindowActual × WindowActual)
  | [] => none
  | a :: rest => match rest.find? (fun b => !a.compatible b) with
    | some b => some (a,b)
    | none => firstPair rest

/-- Sorting and scanning twice return the exact pair selected by source-order search. -/
theorem firstConflict_eq (xs : List WindowActual) : firstConflict xs = firstPair xs := by
  simp only [firstConflict,firstIndex_eq]
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have noHit : (rest.find? fun b => !a.compatible b) = none ↔ rest.all a.compatible := by simp
    cases hit : rest.find? (fun b => !a.compatible b) with
    | none => simpa [firstUnsafe,firstPair,hit,noHit.mp hit] using ih
    | some b =>
      have fails : ¬rest.all a.compatible := by rw [← noHit,hit]; simp
      simp [firstUnsafe,firstPair,hit,fails]

/-- A refused sweep always has a source-ordered witness. -/
theorem firstConflict_none_iff (xs : List WindowActual) : firstConflict xs = none ↔ conflict xs = none := by
  rw [firstConflict_eq,conflict_none_iff]
  induction xs with
  | nil => simp [firstPair]
  | cons a rest ih =>
    have noHit : (rest.find? fun b => !a.compatible b) = none ↔ ∀ b ∈ rest, a.compatible b := by simp
    rw [firstPair,List.pairwise_cons,← noHit]
    cases rest.find? (fun b => !a.compatible b) <;> simp [ih]

end Vive.Core.WindowSeparation
