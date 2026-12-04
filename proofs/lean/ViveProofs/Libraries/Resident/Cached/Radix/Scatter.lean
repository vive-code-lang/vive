-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Counts

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Stable

def Scattered (d : Nat → Nat) (n : Nat) (src dst : IndexMap) :=
  ∀ i, i < n → dst (destination d n src i) = src i

theorem Scattered.pair (p : Plan n src) (h : Scattered d n src dst) (le : i ≤ j) (low : j < n) :
    ∃ a b, a < n ∧ b < n ∧ dst i = src a ∧ dst j = src b ∧
      (d (src a) < d (src b) ∨ (d (src a) = d (src b) ∧ a ≤ b)) := by
  have perm := destinations (d:=d) p
  obtain ⟨a,ha,rfl⟩ := perm.covers (Nat.lt_of_le_of_lt le low)
  obtain ⟨b,hb,rfl⟩ := perm.covers low
  exact ⟨a,b,ha,hb,h _ ha,h _ hb,(location_iff p ha hb).1 le⟩

theorem Scattered.plan (p : Plan n src) (h : Scattered d n src dst) : Plan n dst := by
  have perm := destinations (d:=d) p
  constructor
  · intro i low
    obtain ⟨a,ha,rfl⟩ := perm.covers low
    rw [h _ ha]
    exact p.bound a ha
  · intro i j left right eq
    obtain ⟨a,ha,rfl⟩ := perm.covers left
    obtain ⟨b,hb,rfl⟩ := perm.covers right
    rw [h _ ha,h _ hb] at eq
    rw [p.unique _ _ ha hb eq]

/-- The source index breaks ties between equal low parts of two words. -/
def Before (part : Nat → Nat) (i j : Nat) := part i < part j ∨ (part i = part j ∧ i ≤ j)

structure Ranked (part : Nat → Nat) (n : Nat) (src : IndexMap) : Prop extends Plan n src where
  order : ∀ i j, i ≤ j → j < n → Before part (src i) (src j)

theorem Ranked.reindex (r : Ranked part n src) (eq : ∀ i, i < n → dst i = src i) :
    Ranked part n dst := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i low; rw [eq _ low]; exact r.bound i low
  · intro i j a b same
    rw [eq _ a,eq _ b] at same
    exact r.unique _ _ a b same
  · intro i j lt low
    rw [eq _ (Nat.lt_of_le_of_lt lt low),eq _ low]
    exact r.order i j lt low

/-- A pass extends the ordering by one more significant digit. -/
structure Extends (part d next : Nat → Nat) : Prop where
  different : ∀ i j, d i < d j → next i < next j
  same : ∀ i j, d i = d j → Before part i j → Before next i j

theorem Ranked.pass (r : Ranked part n src) (digits : Extends part d next)
    (out : Scattered d n src dst) : Ranked next n dst := by
  refine ⟨out.plan r.toPlan,?_⟩
  intro i j le low
  obtain ⟨a,b,_,hb,ha',hb',cmp⟩ := out.pair r.toPlan le low
  rw [ha',hb']
  rcases cmp with lt | ⟨eq,le'⟩
  · exact .inl (digits.different _ _ lt)
  · exact digits.same _ _ eq (r.order _ _ le' hb)

theorem Ranked.skip (r : Ranked part n src) (digits : Extends part d next)
    (fixed : ∀ i, i < n → d i = seed) : Ranked next n src := by
  refine ⟨r.toPlan,?_⟩
  intro i j le low
  refine digits.same _ _ ?_ (r.order i j le low)
  exact (fixed _ (r.bound i (Nat.lt_of_le_of_lt le low))).trans (fixed _ (r.bound j low)).symm

end ViveProofs.Libraries.Resident.Cached.Radix
