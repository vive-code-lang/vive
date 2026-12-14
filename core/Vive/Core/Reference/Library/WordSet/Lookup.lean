-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Model

/-! Look up a key by inspecting successive indices of its bucket.
    The cut partitions the chain at its first match. Its prefix
    determines the physical predecessor address on either exit. -/
namespace Vive.Core.Reference.Library.WordSet
section
variable {K : Type} [Key K] [DecidableEq K]

def splitAt (t : Table K) (w : K) := Cut.split (fun i => t.get i==w)
def locate (t : Table K) (w : K) := splitAt t w (t.chain w)
def point (t : Table K) (w : K) := pred (home t.cap w) (locate t w).before
def place? (t : Table K) (w : K) := found (locate t w)

theorem divided (t : Table K) (w : K) : t.chain w=(locate t w).before++(locate t w).rest := Cut.halves ..
theorem hit_ (t : Table K) (w : K) (xs) (h : found (splitAt t w xs) = some i) : i ∈ xs ∧ t.get i=w := by
  rw [splitAt,Cut.first] at h
  have eq := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h,eq_of_beq eq⟩
theorem matching (t : Table K) (w : K) (xs) : (found (splitAt t w xs)).isSome ↔ ∃ i∈xs,t.get i=w := by
  simp [splitAt,Cut.first]

variable {t : Table K}
theorem member (h : t.Valid) (w : K) : (place? t w).isSome = t.contains w := by
  apply Bool.eq_iff_iff.mpr
  simp only [place?,locate,matching,Table.contains,decide_eq_true_eq,h.reachable]
theorem hit (h : t.Valid) (p : place? t w = some i) : t.slots[i]?=some (some w) := by
  obtain ⟨k,e⟩ := hit_ _ _ _ p
  rw [h.stored k,e]
theorem address (h : t.Valid) (cap : 0<t.cap) (w) : (point t w).backed t.cap :=
  h.addr cap (fun _ v => (divided t w).symm ▸ List.mem_append_left _ v)
theorem follows (h : t.Valid) (w) : Walk t.links (point t w) (locate t w).rest := h.paths.routed (divided t w)
theorem missing (t : Table K) (h : place? t w=none) : (locate t w).rest=[] := by
  cases e : (locate t w).rest
  · rfl
  · simp [place?,found,e] at h

end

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
