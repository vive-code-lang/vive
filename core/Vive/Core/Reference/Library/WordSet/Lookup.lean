-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Model

/-! Look up a word by inspecting successive indices of its bucket.
    The cut partitions the chain at its first match. Its prefix
    determines the physical predecessor address on either exit. -/
namespace Vive.Core.Reference.Library.WordSet

structure Cut where
  before : List Nat
  rest : List Nat
def Cut.keep (i : Nat) (c : Cut) := {c with before := i::c.before}
def splitAt (t : Table) (w : UInt64) : List Nat → Cut
  | [] => ⟨[],[]⟩
  | i::is => if t.get i=w then ⟨[],i::is⟩ else (splitAt t w is).keep i
def found (c : Cut) := c.rest.head?
def locate (t : Table) (w : UInt64) := splitAt t w (t.chain w)
def point (t : Table) (w : UInt64) := pred (home t.cap w) (locate t w).before
def place? (t : Table) (w : UInt64) := found (locate t w)

theorem halves_ (t : Table) (w : UInt64) (xs) : xs=(splitAt t w xs).before++(splitAt t w xs).rest := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [splitAt]; split
    · rfl
    · exact congrArg (List.cons i) ih
theorem divided (t : Table) (w : UInt64) : t.chain w=(locate t w).before++(locate t w).rest := halves_ ..
theorem hit_ (t : Table) (w : UInt64) (xs) (h : found (splitAt t w xs) = some i) : i ∈ xs ∧ t.get i=w := by
  induction xs with
  | nil => cases h
  | cons j js ih =>
    rw [splitAt] at h; split at h
    · cases h; exact ⟨.head _,by assumption⟩
    · obtain ⟨k,v⟩ := ih h; exact ⟨.tail _ k,v⟩
theorem matching (t : Table) (w : UInt64) (xs) : (found (splitAt t w xs)).isSome ↔ ∃ i∈xs,t.get i=w := by
  induction xs with
  | nil => simp [found,splitAt]
  | cons i xs ih =>
    rw [splitAt]
    by_cases e : t.get i = w
    · rw [if_pos e]; exact iff_of_true rfl ⟨i,.head _,e⟩
    · rw [if_neg e]
      change (found (splitAt t w xs)).isSome ↔ _
      rw [ih]; simp [e]

theorem member (h : t.Valid) (w : UInt64) : (place? t w).isSome = t.contains w := by
  apply Bool.eq_iff_iff.mpr
  simp only [place?,locate,matching,Table.contains,decide_eq_true_eq,h.reachable]
theorem hit (h : t.Valid) (p : place? t w = some i) : t.slots[i]?=some (some w) := by
  obtain ⟨k,e⟩ := hit_ _ _ _ p
  rw [h.stored k,e]
theorem address (h : t.Valid) (cap : 0<t.cap) (w) : (point t w).backed t.cap :=
  h.addr cap (fun _ v => (divided t w).symm ▸ List.mem_append_left _ v)
theorem follows (h : t.Valid) (w) : Walk t.links (point t w) (locate t w).rest := h.paths.routed (divided t w)
theorem missing (t : Table) (h : place? t w=none) : (locate t w).rest=[] := by
  cases e : (locate t w).rest
  · rfl
  · simp [place?,found,e] at h

structure Request where
  table : Table
  valid : table.Valid
  key : UInt64
  mem : Memory
  policy : RunPolicy
abbrev Request.t (r : Request) := r.table
def Request.root (r : Request) := home r.t.cap r.key
def Request.nodes (r : Request) := r.t.chain r.key
def Request.position (r : Request) := point r.t r.key
def Request.index (r : Request) := place? r.t r.key
def Request.has (r : Request) := r.t.contains r.key
theorem Request.present (r : Request) : r.index.isSome = r.has := member r.valid r.key
theorem Request.matched (r : Request) (hit : r.index = some i) : r.t.get i=r.key := (hit_ _ _ _ hit).2

end Vive.Core.Reference.Library.WordSet
