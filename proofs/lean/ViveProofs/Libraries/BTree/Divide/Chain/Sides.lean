-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Model

namespace ViveProofs.Libraries.BTree.Divide

open Resident.Stable (Indices)
variable {v : Arena} (x : Entry.Needle v)

theorem separate (low : i<(side x false).n) (up : j<(side x true).n) :
    (side x false).slot i ≠ (side x true).slot j := by
  intro hit
  have eq := v.unique _ _ ((side x false).live low) ((side x true).live up) hit
  change i<x.place at low
  change 0+i=x.place+j at eq
  omega

theorem apart (on : i<(moving x).n) (keep : j<(staying x).n) :
    (moving x).slot i ≠ (staying x).slot j := by
  unfold moving staying at *
  cases h : high x <;> simp only [h,Bool.not_true,Bool.not_false] at *
  · exact separate x on keep
  exact Ne.symm (separate x keep on)

theorem either (live : i<v.n) :
    (∃ k, k<(moving x).n ∧ (moving x).start+k=i) ∨
      (∃ k, k<(staying x).n ∧ (staying x).start+k=i) := by
  have sides : (∃ k, k<(side x false).n ∧ (side x false).start+k=i) ∨
      (∃ k, k<(side x true).n ∧ (side x true).start+k=i) := by
    by_cases low : i<x.place
    · exact .inl ⟨i,low,Nat.zero_add _⟩
    exact .inr ⟨i-x.place,by change _<v.n-x.place;omega,by change x.place+_=i;omega⟩
  unfold moving staying
  cases high x
  · exact sides
  exact sides.symm

/-- The second walk cannot overwrite any link installed by the
    first. Both preserve the preexisting free-slot chain. -/
structure Linked (w : Indices) : Prop extends Indices.Same v.links w where
  moving_ : (moving x).Linked w (moving x).n
  staying_ : (staying x).Linked w (staying x).n
  empty : ∀ i, v.cells[i]?.join=none → w.map i=v.links.map i

theorem Slice.away (s : Slice v) (low : i<s.n) (empty : v.cells[j]?.join=none) : s.slot i≠j := by
  intro eq
  rw [←eq,Slice.slot,v.resident _ (s.live low)] at empty
  cases empty

theorem linked (a : (side x false).Edits v.links w x.place)
    (b : (side x true).Edits w z (v.n-x.place)) : Linked x z := by
  have chain (up : Bool) : (side x up).Linked z (side x up).n := by
    cases up
    · intro j low
      rw [b.outside _ (fun _ hi => Ne.symm (separate x low hi))]
      exact a.chain _ low
    exact b.chain
  refine ⟨a.toSame.trans b.toSame,chain _,chain _,fun i off => ?_⟩
  rw [b.outside _ (fun _ h => (side x true).away h off),a.outside _ (fun _ h => (side x false).away h off)]

end ViveProofs.Libraries.BTree.Divide
