-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Edit

/-! Changing one slot is observable only for the old and new key.
    Removing a unique key leaves every other lookup intact. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t u : Table K} {x : Pair K} {k : K} {i j : Nat} {val : Option (Pair K)}

theorem old_at (hit : (t.put i none).at? j = some x) : t.at? j = some x ∧ i ≠ j := by
  have ne : i ≠ j := by
    intro e
    subst j
    have lt : i < t.width := by simpa using inside hit
    simp [put_hit lt] at hit
  exact ⟨by simpa [ne] using hit,ne⟩

theorem Unique.erase (unique : t.Unique) (i : Nat) : (t.put i none).Unique :=
  fun a b k v w h h' => unique a b k v w (old_at h).1 (old_at h').1

theorem Unique.remove [DecidableEq K] (unique : t.Unique) (hit : t.at? i = some x) : (t.put i none).get x.key = none := by
  apply (missing ..).mpr
  intro j b e
  obtain ⟨a,ne⟩ := old_at e
  exact ne (unique i j x.key x.value b hit a)

theorem agrees [DecidableEq K] (ut : t.Unique) (uu : u.Unique)
    (equiv : ∀ v, (∃ i, t.at? i = some ⟨k,v⟩) ↔ ∃ j, u.at? j = some ⟨k,v⟩) :
    t.get k = u.get k := by
  apply Option.ext
  intro v
  change t.get k = some v ↔ u.get k = some v
  rw [ut.lookup,uu.lookup]
  exact equiv v

theorem unaffected [DecidableEq K] (ut : t.Unique) (uu : (t.put i val).Unique) (lt : i < t.width)
    (prev : ∀ v, t.at? i ≠ some ⟨k,v⟩) (next : ∀ v, val ≠ some ⟨k,v⟩) :
    (t.put i val).get k = t.get k := by
  apply agrees uu ut
  intro v
  apply exists_congr
  intro j
  by_cases same : i = j
  · subst j
    simp [put_hit lt,prev v,next v]
  · rw [put_ne same]

theorem Unique.removed [DecidableEq K] (ut : t.Unique) (hit : t.at? i = some x) (k : K) :
    (t.put i none).get k = if k = x.key then none else t.get k := by
  by_cases e : k = x.key
  · subst k; rw [if_pos rfl,ut.remove hit]
  · rw [if_neg e]
    exact unaffected ut (ut.erase _) (inside hit)
      (fun v h => e (congrArg Pair.key (Option.some.inj (h.symm.trans hit)))) (by simp)

/-- Writing at i preserves uniqueness if i was the only possible
    position of the incoming key. -/
theorem Unique.write (ut : t.Unique) (lt : i < t.width)
    (target : ∀ j v, t.at? j = some ⟨x.key,v⟩ → i = j) : (t.put i x).Unique := by
  intro a b k v w h g
  by_cases atA : i = a
  · subst a
    by_cases atB : i = b
    · exact atB
    rw [put_hit lt] at h
    rw [put_ne atB] at g
    have eq : x.key = k := congrArg Pair.key (Option.some.inj h)
    subst k
    exact target b _ g
  rw [put_ne atA] at h
  by_cases atB : i = b
  · subst b
    rw [put_hit lt] at g
    have eq : x.key = k := congrArg Pair.key (Option.some.inj g)
    subst k
    exact (target a _ h).symm
  rw [put_ne atB] at g
  exact ut a b k v w h g

end Table

end Vive.Core.Reference.Library.WordMap
