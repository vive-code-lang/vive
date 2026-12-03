-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Uses

/-! Storage bounds count logical entries and cursors. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

private theorem keys (m : Counts) : m.keys.Nodup := by
  simpa [List.Nodup] using Std.HashMap.distinct_keys (m := m)

private theorem le {xs ys : List String} (once : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  simpa using Worklist.within (f := fun _ : String => 1) (ys := ys) once (fun _ h _ => sub h)

theorem sizes (g : Calls) (entry : String) :
    let s := analyze g entry
    s.counts.size = s.order.size ∧ s.uses.size ≤ s.order.size := by
  let s := analyze g entry
  have known (x : String) : x ∈ s.counts.keys ↔ x ∈ s.order.toList := by
    rw [present]
    rw [Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
  have once : s.order.toList.Nodup := (inventory g entry).1.1
  have included : s.uses.keys ⊆ s.order.toList := by
    intro x k
    apply Decidable.byContradiction
    intro missing
    have none_ : s.uses[x]? = none := untouched missing
    simp [Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,none_] at k
  have up := le (keys s.counts) (fun x h => (known x).mp h)
  have down := le once (fun x h => (known x).mpr h)
  have under := le (keys s.uses) included
  simp only [Std.HashMap.length_keys,Array.length_toList] at up down under
  exact ⟨Nat.le_antisymm up down,under⟩

/-- Occupied entries in the two output maps and in the postorder array. -/
def entries (s : Reachability) := s.order.size + s.uses.size + s.counts.size

private theorem entries_mark (s : Reachability) (n) : entries s ≤ entries (mark s n) := by
  have h := Std.HashMap.size_le_size_insert (m := s.counts) (k := n) (v := 0)
  unfold entries mark; dsimp only; omega

private theorem entries_charge (s : Reachability) (n) : entries s ≤ entries (charge s n) := by
  simp only [entries,charge,Std.HashMap.size_alter,Option.isNone_some,Option.isSome_some,Bool.false_eq_true,and_false,if_false]
  split <;> omega

private theorem entries_publish (s : Reachability) (c) : entries s ≤ entries (publish s c) := by
  have h := Std.HashMap.size_le_size_insert (m := s.counts) (k := c.name) (v := c.total)
  simp only [entries,publish,Array.size_push]
  omega

theorem Scan.grows (run : Scan g s c n out) : entries s ≤ entries out := by
  induction run with
  | done => exact entries_publish _ _
  | outside _ _ _ ih => exact ih
  | active _ _ _ _ ih | cached _ _ _ _ ih => exact Nat.le_trans (entries_charge _ _) ih
  | fresh _ _ _ _ _ inner rest =>
    exact Nat.le_trans (entries_charge _ _) (Nat.le_trans (entries_mark _ _) (Nat.le_trans inner rest))

/-- Count logical table entries plus live cursors at each step, from
    the first call to the final return. Descending suspends one parent. -/
def Scan.peak : Scan g s c n out → Nat
  | .done _ => max (entries s + 1) (entries (publish s c))
  | .outside _ _ rest | .active _ _ _ rest | .cached _ _ _ rest => max (entries s + 1) rest.peak
  | .fresh _ _ _ inner rest => max (entries s + 1) (max (1 + inner.peak) rest.peak)

theorem Scan.peak_bound (run : Scan g s c n out) : run.peak ≤ entries out + run.height := by
  have start : entries s + 1 ≤ entries out + run.height := Nat.add_le_add run.grows run.height_bound.1
  induction run with
  | done => simp only [peak,height] at *; omega
  | outside _ _ tail ih | active _ _ _ tail ih | cached _ _ _ tail ih =>
    have h := ih (Nat.add_le_add tail.grows tail.height_bound.1)
    simp only [peak,height] at *
    omega
  | fresh _ _ _ inside next inner rest =>
    have h := inner (Nat.add_le_add inside.grows inside.height_bound.1)
    have k := rest (Nat.add_le_add next.grows next.height_bound.1)
    have := next.grows
    simp only [peak,height] at *
    omega

theorem space (run : Scan g (mark {} entry) (initial g entry) n (analyze g entry)) :
    run.peak ≤ 4 * (analyze g entry).order.size := by
  have eq := sizes g entry
  have same : (analyze g entry).order.toList = run.published := run.publications
  have h := run.height_bound.2
  rw [←same,Array.length_toList] at h
  have lim := run.peak_bound
  unfold entries at lim
  dsimp only at eq
  omega

end ViveProofs.Cost.CallPlan
