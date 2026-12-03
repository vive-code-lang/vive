-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Lifetime

/-! The ledger of a finite Reference execution compares its two observable
states. Each owner starts in the incoming frame or is issued by the allocator.
At the end, its occurrence belongs to the outgoing frame or to the receipts
appended during this execution. A handle is identified by its family and token.
The frame can include suspended callers or an entire task tree. -/

namespace ViveProofs.Execution
open Vive.Core.Reference Ownership

def newReleases (m n : Memory) : List Nat :=
  n.released.toList.drop m.released.size

def newHandleReleases (m n : Memory) : List (String × Nat) :=
  n.hostReleased.toList.drop m.hostReleased.size

/-- The half-open interval [m.owners, n.owners) contains exactly the IDs
issued since m. Old receipts keep their positions in the two streams. -/
structure Ledger (before : Asset → Nat) (m : Memory) (after : Asset → Nat) (n : Memory) : Prop where
  issuance : m.owners ≤ n.owners
  logs : Appends m n
  owners : ∀ i, after (.owner i) + (newReleases m n).count i =
    before (.owner i) + (if m.owners ≤ i ∧ i < n.owners then 1 else 0)
  handles : ∀ key, after (.handle key) + (newHandleReleases m n).count key = before (.handle key)
  capacity : n.held + before .capacity = m.held + after .capacity

private theorem suffix_count [BEq α] {xs ys : Array α}
    (appended : xs.toList <+: ys.toList) (x : α) :
    ys.toList.count x = xs.toList.count x + (ys.toList.drop xs.size).count x := by
  obtain ⟨added, eq⟩ := appended
  rw [← eq, List.count_append, ← Array.length_toList, List.drop_left]

private theorem issued_count (i : Nat) (h : m ≤ n) :
    (if i < n then 1 else 0) = (if i < m then 1 else 0) + (if m ≤ i ∧ i < n then 1 else 0) := by
  split <;> split <;> split <;> omega

theorem ledger (balance : Balance before m after n) (logs : Appends m n) :
    Ledger before m after n := by
  have issued := balance.1
  refine ⟨issued, logs, ?_, ?_, ?_⟩
  · intro i
    have issuedHere := issued_count i issued
    have eq := balance.2 (.owner i)
    simp only [Asset.held, Asset.released, suffix_count logs.1] at eq
    unfold newReleases
    omega
  · intro key
    have eq := balance.handles key
    rw [suffix_count logs.2] at eq
    unfold newHandleReleases
    omega
  · have eq := balance.2 .capacity
    simp only [Asset.held, Asset.released] at eq
    omega

/-- Observing the ledger is equivalent to the machine's balance law with
append-only receipts. In particular it composes across intermediate states. -/
theorem Ledger.balance (h : Ledger before m after n) : Balance before m after n := by
  have issued := h.issuance
  refine ⟨issued, ?_⟩
  intro a
  cases a with
  | owner i =>
    have issuedHere := issued_count i issued
    have eq := h.owners i
    unfold newReleases at eq
    simp only [Asset.held, Asset.released, suffix_count h.logs.1]
    omega
  | handle key =>
    have eq := h.handles key
    unfold newHandleReleases at eq
    simp only [Asset.held, Asset.released, suffix_count h.logs.2]
    omega
  | capacity =>
    have eq := h.capacity
    simp only [Asset.held, Asset.released]
    omega

theorem Ledger.trans (first : Ledger b m t n) (next : Ledger t n u o) : Ledger b m u o :=
  ledger (first.balance.trans next.balance) (first.logs.trans next.logs)

/-- A covered identity has one location at this observation. An identity
outside the account has zero occurrences in both places. -/
inductive Disposition (covered : Prop) : Nat → Nat → Prop
  | live : covered → Disposition covered 1 0
  | released : covered → Disposition covered 0 1
  | outside : ¬ covered → Disposition covered 0 0

private theorem disposition {P : Prop} [Decidable P] {live receipts : Nat}
    (counts : live + receipts = if P then 1 else 0) : Disposition P live receipts := by
  by_cases h : P
  · simp only [h, if_true] at counts
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (live = 1 ∧ receipts = 0) ∨ (live = 0 ∧ receipts = 1) := by omega
    · exact .live h
    · exact .released h
  · simp only [h, if_false] at counts
    obtain ⟨rfl, rfl⟩ : live = 0 ∧ receipts = 0 := by omega
    exact .outside h

theorem Ledger.partition (h : Ledger before m after n) (initial : Valid m before) :
    (∀ i, Disposition (before (.owner i) = 1 ∨ m.owners ≤ i ∧ i < n.owners)
      (after (.owner i)) ((newReleases m n).count i)) ∧
    (∀ k, Disposition (before (.handle k) = 1) (after (.handle k)) ((newHandleReleases m n).count k)) := by
  constructor
  · intro i
    apply disposition
    have possible := initial.owners i
    have eq := h.owners i
    split at eq <;> split at possible <;> split <;> omega
  · intro k
    apply disposition
    have possible := initial.tokens k
    have eq := h.handles k
    split <;> omega

private theorem Disposition.finished {P : Prop} [Decidable P] {receipts : Nat} (done : Disposition P 0 receipts) :
    receipts = if P then 1 else 0 := by
  cases done with
  | released yes => rw [if_pos yes]
  | outside no => rw [if_neg no]

/-- On unwind the account is empty. Every incoming or freshly issued owner
has one new receipt, and the capacity held outside the entry is recovered. -/
theorem Ledger.fault (h : Ledger before m (fun _ => 0) n) (initial : Valid m before) :
    (∀ i, (newReleases m n).count i =
      if before (.owner i) = 1 ∨ m.owners ≤ i ∧ i < n.owners then 1 else 0) ∧
    (∀ k, (newHandleReleases m n).count k = if before (.handle k) = 1 then 1 else 0) ∧
    n.held = m.held - before .capacity := by
  obtain ⟨owners, handles⟩ := h.partition initial
  refine ⟨fun i => (owners i).finished, fun k => (handles k).finished, ?_⟩
  have eq := h.capacity
  omega

private theorem count_range (i start len : Nat) :
    (List.range' start len).count i = if start ≤ i ∧ i < start + len then 1 else 0 := by
  induction len generalizing start with
  | zero => simp; split <;> omega
  | succ len ih =>
    rw [List.range'_succ, List.count_cons, ih]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

private theorem perm_count {xs ys : List α} [DecidableEq α] [cmp : BEq α] [LawfulBEq α]
    (counts : ∀ a, xs.count a = ys.count a) : xs.Perm ys := by
  have op : @BEq.beq α cmp = @BEq.beq α instBEqOfDecidableEq := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp
  have eq : cmp = instBEqOfDecidableEq := congrArg BEq.mk op
  rw [eq] at counts
  exact List.perm_iff_count.mpr counts

/-- In terms of the actual destruction inventories, the outgoing owners
and appended receipts form a permutation of the incoming and issued IDs.
The log may record releases in a different order from allocation. -/
theorem Ledger.inventory {incoming outgoing : Destruction.Inventory}
    (h : Ledger (fun a => a.units incoming) m (fun a => a.units outgoing) n) :
    (outgoing.owners ++ newReleases m n).Perm (incoming.owners ++ List.range' m.owners (n.owners - m.owners)) ∧
    (outgoing.handles ++ newHandleReleases m n).Perm incoming.handles ∧
    n.held + incoming.capacity = m.held + outgoing.capacity := by
  have bound := h.issuance
  have last : m.owners + (n.owners - m.owners) = n.owners := by omega
  refine ⟨perm_count ?_, perm_count ?_, h.capacity⟩
  · intro i
    rw [List.count_append, List.count_append, count_range, last]
    exact h.owners i
  · intro k
    rw [List.count_append]
    exact h.handles k

/-- A call supplying and returning no owned assets records every owner it
created, exactly once, and returns the host's original capacity. -/
theorem Ledger.empty (h : Ledger (fun _ => 0) m (fun _ => 0) n) :
    (newReleases m n).Perm (List.range' m.owners (n.owners - m.owners)) ∧
    newHandleReleases m n = [] ∧ n.held = m.held := by
  have fromEmpty : Ledger (fun a => a.units {}) m (fun a => a.units {}) n := by
    simpa only [Asset.empty] using h
  simpa using fromEmpty.inventory

end ViveProofs.Execution
