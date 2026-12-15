-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Model

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort

/-- Completing the suffix and rebuilding the index never relocates
    a live slot or changes the set of holes. -/
theorem Outcome.storage (h : Outcome v f k out) (low : k ≤ v.n) :
    let u := scan v f k
    out.n = u.n ∧ out.cells = u.cells ∧ out.free = u.free ∧ out.top = v.top ∧
      v.links.Same out.links ∧ v.nodes.Same out.nodes := by
  let c := complete v f k
  have same := complete_same v f low (Nat.le_refl _)
  have count := (survivors_count v c).trans same.1
  cases h with
  | kept _ => exact ⟨count,same.2.1,rfl,rfl,(Prefix.scanned v f low).links,.refl _⟩
  | built _ proof => exact ⟨count,same.2.1,same.2.2.1,rfl,(Prefix.scanned v c (Nat.le_refl _)).links,⟨proof.id_,proof.size⟩⟩

theorem Outcome.resident (h : Outcome v f k out) (low : k ≤ v.n) (live : i < v.n) :
    out.cells[v.slot i]? = some (binding v f k i) := by
  rw [(h.storage low).2.1]
  exact (Prefix.scanned v f low).here i live

private theorem freed (v : Arena) (f : Choice) (links : v.cells.size ≤ v.links.size)
    (removed : f i = none) (old : i < k) (low : k ≤ v.n) :
    (scan v f k).links.map (v.slot i) = (scan v f i).free.toNat := by
  induction k with
  | zero => omega
  | succ k ih =>
    have live : k < v.n := low
    let u := scan v f k
    by_cases same : i=k
    · subst i
      rw [scan,removed]
      exact u.links.at_write ((Prefix.scanned v f (by omega)).room links live) (UInt64.toNat_lt _)
    have different : v.slot k ≠ v.slot i := fun eq => same (v.unique _ _ (by omega) live eq.symm)
    have earlier := ih (by omega) (by omega)
    rw [scan]
    cases f k <;> exact (u.links.kept different).trans earlier

/-- Each removed slot continues to point to the free head it
    replaced, even if the caller finished early. -/
theorem Outcome.recycled (h : Outcome v f k out) (low : k ≤ v.n) (space : v.cells.size ≤ v.links.size)
    (old : i < k) (removed : f i = none) :
    out.links.map (v.slot i) = (scan v f i).free.toNat := by
  cases h with
  | kept _ => exact freed v f space removed old low
  | built _ _ =>
    have absent : complete v f k i = none := by simp [complete,old,removed]
    have same := freed v (complete v f k) space absent (Nat.lt_of_lt_of_le old low) (Nat.le_refl _)
    rw [complete_prefix v f k (Nat.le_of_lt old)] at same
    exact same

end ViveProofs.Libraries.BTree.Retain.Finish
