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

class QueryKey (K : Type) [Key K] where
  valid : Table K → Prop
  full : ∀ {t}, valid t → t.Valid
  same : K → K → Bool
  select : Table K → K → K
  agrees : ∀ {t}, valid t → ∀ k x, x∈t.items → (same x k ↔ x=select t k)
  digest : ∀ (t : Table K) k, Key.digest (select t k)=Key.digest k
  fresh : ∀ {t} k, select t k ∉ t.items → select t k=k

instance : QueryKey UInt64 where
  valid := Table.Valid
  full v := v
  same := (· == ·)
  select _ k := k
  agrees _ _ _ _ := beq_iff_eq
  digest _ _ := rfl
  fresh _ _ := rfl

structure Request (K : Type := UInt64) [Key K] [QueryKey K] where
  table : Table K
  invariant : QueryKey.valid table
  query : K
  mem : Memory
  policy : RunPolicy

namespace Request
variable {K : Type} [Key K] [QueryKey K]
abbrev t (r : Request K) := r.table
def key (r : Request K) := QueryKey.select r.t r.query
theorem valid (r : Request K) : r.t.Valid := QueryKey.full r.invariant
theorem digest (r : Request K) : Key.digest r.key=Key.digest r.query := QueryKey.digest ..
def root (r : Request K) := home r.t.cap r.key
def nodes (r : Request K) := r.t.chain r.key

variable [DecidableEq K]
def position (r : Request K) := point r.t r.key
def index (r : Request K) := place? r.t r.key
def has (r : Request K) := r.t.contains r.key
theorem present (r : Request K) : r.index.isSome = r.has := member r.valid r.key
theorem matched (r : Request K) (hit : r.index = some i) : r.t.get i=r.key := (hit_ _ _ _ hit).2
theorem fresh (r : Request K) (absent : r.has=false) : r.key=r.query :=
  QueryKey.fresh _ (of_decide_eq_false absent)

def queryWork (t : Table K) (key : K) :=
  let n := Key.work key
  n+(1+n)*(locate t (QueryKey.select t key)).before.length
def work (r : Request K) := queryWork r.t r.query

theorem bound {t : Table K} (v : t.Valid) (k : K) (zero : Key.work k=0) : queryWork t k ≤ t.top := by
  simp only [queryWork,zero]
  have len : (t.chain (QueryKey.select t k)).length ≤ t.top := v.steps _
  rw [divided,List.length_append] at len
  omega
theorem word_bound (r : Request) : r.work ≤ r.t.top := bound r.valid r.query rfl
end Request
end Vive.Core.Reference.Library.WordSet
