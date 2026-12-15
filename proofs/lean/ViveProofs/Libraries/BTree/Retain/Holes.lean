-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Choice
import ViveProofs.Libraries.BTree.Insert.Reuse

namespace ViveProofs.Libraries.BTree.Retain

open Vive.Core Reference
variable {v : Arena}

/-- While the old index is still in use, only removed slots
    join the free list. Kept slots form a separate chain. -/
structure Holes (v : Arena) (u : State) (xs : List Nat) : Prop where
  count : v.top.toNat=u.n+xs.length
  unique : xs.Nodup
  empty : ∀ j, j∈xs → j<v.top.toNat ∧ u.cells[j]?.join=none
  free : u.free.toNat=Insert.head xs
  chain : Insert.Chain u.links xs

namespace Holes

private theorem step (ready : Insert.SlotsReady v old) (s : Holes v u xs) (scan_ : Prefix v f k u) (live : k<v.n) :
    ∃ ys, Holes v (u.decide v k (f k)) ys := by
  have inside : v.slot k<u.cells.size := scan_.width.symm ▸ v.inside live
  have low := ready.used k live
  have fit : v.slot k+1<UInt64.size := by have := v.inside live;have := v.width;omega
  have held := scan_.holds live (Nat.le_refl _)
  have off : v.slot k∉xs := by
    intro h
    have vacant := (s.empty _ h).2
    rw [held] at vacant
    cases vacant
  have keep (b : Option Value) (i : Nat) (hit : i∈xs) :
      i<v.top.toNat ∧ (u.cells.set! (v.slot k) b)[i]?.join=none := by
    have different : v.slot k≠i := fun same => off (same ▸ hit)
    simpa [different] using s.empty i hit
  cases f k with
  | some val => exact ⟨xs,s.count,s.unique,keep _,s.free,s.chain.write off⟩
  | none =>
    have n := scan_.count
    have count := s.count
    have room := scan_.room ready.links live
    refine ⟨v.slot k::xs,by change v.top.toNat=u.n-1+(xs.length+1);omega,
      List.nodup_cons.mpr ⟨off,s.unique⟩,?_,UInt64.toNat_ofNat_of_lt' fit,?_⟩
    · intro i hit
      cases List.mem_cons.mp hit with
      | inl eq => subst i;exact ⟨low,by simp [State.decide,State.take,State.hole,inside]⟩
      | inr old => exact keep none i old
    exact .cons ((u.links.at_write room (UInt64.toNat_lt _)).trans s.free) (s.chain.write off)

theorem scanned (ready : Insert.SlotsReady v old) (f : Choice) (low : k≤v.n) : ∃ xs, Holes v (scan v f k) xs := by
  induction k with
  | zero => exact ⟨old,ready.count,ready.unique,ready.empty,ready.free,ready.chain⟩
  | succ k ih =>
    obtain ⟨_,s⟩ := ih (by omega)
    exact step ready s (Prefix.scanned v f (by omega)) (by omega)

end Holes
end ViveProofs.Libraries.BTree.Retain
