-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Code

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort Traversal

variable {v : Arena} {f : Choice}

private theorem end_ (g : Layout p q) (u : State) (ready : Current v 0 t v.n)
    (more : Runs p pol q m P 11 (opened u v t)) : Runs p pol q m P 5 (reading u v t) := by
  have sel : visit v 0 v.n = none := by simp [visit]
  obtain ⟨_,dst,done,_,_,same⟩ := Advance.current (pol:=pol) (m:=m) g.advance ready
  rw [sel,same sel] at done
  intro s
  refine At.clear (g.body.site 5) 9 rfl ?_
  refine At.call g.step (g.body.site 6) id done rfl (restore_keep rfl) ?_
  refine At.clear (g.body.site 22) 8 rfl ?_
  exact At.rebase more rfl

private theorem one (g : Layout p q) (u : State) (ready : Current v 0 t i) (lt : i < v.n)
    (space : v.slot i < u.links.size)
    (more : ∀ dst, Current v 0 dst (i+1) → t.path.Same dst.path → Runs p pol q m P 5 (reading (u.keep v i) v dst)) :
    Runs p pol q m P 5 (reading u v t) := by
  have sel : visit v 0 i = some i := by simp [visit,lt]
  obtain ⟨_,dst,done,pos,same,_⟩ := Advance.current (pol:=pol) (m:=m) g.advance ready
  rw [sel] at done
  have endRank : Current v 0 dst (i+1) := by simpa [after,sel,past] using pos
  intro s
  refine At.clear (g.body.site 5) 9 rfl ?_
  refine At.call g.step (g.body.site 6) (fun b => ((b.set 5 dst.path.slot).set 6 (reg dst.used)).set 9 (reg (v.slot i)))
    done rfl (Resident.restore_three rfl) ?_
  refine Resident.Stable.Indices.store (j:=u.head.toNat) (g.body.site 7) u.links rfl rfl
    (by rw [show u.head.toNat.toUInt64 = u.head from UInt64.ofNat_toNat];rfl) space (v.slot_fit lt) ?_
  refine At.bin (g.body.site 9) (inc (v.slot i)) rfl ?_
  refine At.jump (g.body.site 10) ?_
  exact At.rebase (more dst endRank same) rfl

/-- Link the original suffix without touching any resident or
    invoking a predicate on its behalf. -/
theorem suffix (g : Layout p q) (ready : Current v 0 t k) (space : v.cells.size ≤ v.links.size)
    (more : ∀ dst, t.path.Same dst.path → Runs p pol q m P 11 (opened (scan v (complete v f k) v.n) v dst)) :
    Runs p pol q m P 5 (reading (scan v f k) v t) := by
  let c := complete v f k
  have loop (left : Nat) : ∀ i dst, k ≤ i → i+left=v.n → Current v 0 dst i → t.path.Same dst.path →
      Runs p pol q m P 5 (reading (scan v c i) v dst) := by
    induction left with
    | zero =>
      intro i dst _ eq pos same
      have : i = v.n := by omega
      subst i
      exact end_ g _ pos (more dst same)
    | succ left ih =>
      intro i dst bound eq pos same
      have live : i < v.n := by omega
      have room := (Prefix.scanned v c (Nat.le_of_lt live)).room space live
      refine one g _ pos live room ?_
      intro out at_ held
      rw [←keep_suffix v f bound live]
      exact ih _ _ (by omega) (by omega) at_ (same.trans held)
  rw [←complete_prefix v f k (Nat.le_refl k)]
  have bound : k ≤ v.n := ready.stack.bound
  exact loop (v.n-k) k t (by omega) (by omega) ready (.refl _)

end ViveProofs.Libraries.BTree.Retain.Finish
