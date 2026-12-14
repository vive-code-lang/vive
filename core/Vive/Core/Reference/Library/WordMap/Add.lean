-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Content
import Vive.Core.Reference.Library.WordMap.Probe

/-! Putting a pair at the probe cursor updates exactly one key. Its path
    was occupied before this operation, and the write creates no new
    vacancy on any other key’s path. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable [KeyForm K] [DecidableEq K] {t : Table K} {x : Pair K} {k : K}

def add (t : Table K) (x : Pair K) := t.put (t.cursor x.key) x

/-- An existing key fits in its own slot. A new key needs usable room. -/
def Accepts (t : Table K) (x : Pair K) := (t.get x.key).isSome ∨ t.len < t.capacity

@[simp] theorem add_width (t : Table K) (x : Pair K) : (t.add x).width = t.width := put_width ..
@[simp] theorem add_capacity (t : Table K) (x : Pair K) : (t.add x).capacity = t.capacity := by simp [capacity]

omit [KeyForm K] in
theorem Accepts.nz (h : t.Accepts x) : t.width ≠ 0 := by
  rcases h with hit | free
  · obtain ⟨_,v⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨_,got⟩ := present v
    have := inside got
    omega
  · unfold capacity room at free; omega

theorem Valid.same (v : t.Valid) (hit : t.at? j = some ⟨k,w⟩) : t.cursor k = j := by
  have e := v.terminal k
  rw [stored v.unique hit] at e
  exact v.unique _ _ _ w w e hit

theorem Valid.path (v : t.Valid) (lt : j < t.width) (h : t.dist k j < t.dist k (t.cursor k)) : t.at? j ≠ none := by
  rw [cursor,dist_pos (v.depth_lt (by omega) k)] at h
  obtain ⟨x,e,_⟩ := before h
  rw [pos_dist lt] at e
  simp [e]

theorem Valid.count (v : t.Valid) (nz : t.width ≠ 0) (x : Pair K) :
    (t.add x).len = t.len + if (t.get x.key).isSome then 0 else 1 := by
  have hit := v.terminal x.key
  cases e : t.get x.key <;> rw [e] at hit
  · exact insert_len (v.cursor_lt nz _) hit
  · exact replace_len hit

private theorem Valid.reaches (v : t.Valid) (nz : t.width ≠ 0) (x : Pair K) : (t.add x).Reachable := by
  let i := t.cursor x.key
  have ok := v.cursor_lt nz x.key
  intro j y hit a lt earlier
  simp only [add_width,dist] at earlier lt
  change t.dist y.key a < t.dist y.key j at earlier
  change (t.put i x).at? j = some y at hit
  change (t.put i x).at? a ≠ none
  by_cases isTarget : i = a
  · subst a; rw [put_hit ok]; simp
  rw [put_ne isTarget]
  by_cases new : i = j
  · subst j
    rw [put_hit ok] at hit
    cases hit
    exact v.path lt earlier
  · rw [put_ne new] at hit
    exact v.reachable j _ hit _ lt earlier

theorem Valid.add (v : t.Valid) (h : t.Accepts x) : (t.add x).Valid := by
  refine ⟨by simpa using v.layout,?_,?_,v.reaches h.nz x⟩
  · rw [v.count h.nz x,add_capacity]
    have le := v.load
    rcases h with found | spare
    · simp [found,le]
    · split <;> omega
  · exact v.unique.write (v.cursor_lt h.nz x.key) (fun _ _ hit => v.same hit)

theorem Valid.updated (v : t.Valid) (h : t.Accepts x) (k : K) :
    (t.add x).get k = if k = x.key then some x.value else t.get k := by
  have ok := v.add h
  have cursor := v.cursor_lt h.nz x.key
  by_cases eq : k = x.key
  · subst k
    rw [if_pos rfl]
    exact stored ok.unique (put_hit cursor)
  rw [if_neg eq]
  exact unaffected v.unique ok.unique cursor (fun _ hit => eq (v.cursor_key hit))
    (fun _ hit => eq (congrArg Pair.key (Option.some.inj hit.symm)))

end Table

end Vive.Core.Reference.Library.WordMap
