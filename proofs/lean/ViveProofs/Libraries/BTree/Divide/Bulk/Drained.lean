-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Sides

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v : Arena} {cells : Array (Option Value)}

namespace Slice

/-- Only ranks at and beyond the remaining length have left
    this slice. All other slots, including holes, are intact. -/
structure Drained (x : Slice v) (i : Nat) (cells : Array (Option Value)) : Prop where
  size : cells.size=v.cells.size
  entry : ∀ j, j<x.n → cells[x.slot j]?=some (if j<i then some (v.pair (x.start+j)) else none)
  outside : ∀ j, (∀ k, k<x.n → x.slot k≠j) → cells[j]?=v.cells[j]?

namespace Drained

variable {x : Slice v}

theorem start (x : Slice v) : x.Drained x.n v.cells :=
  ⟨rfl,fun _ low => by rw [if_pos low];exact v.resident _ (x.live low),fun _ _ => rfl⟩

theorem item (a : x.Drained (i+1) cells) (lt : i<x.n) :
    cells[x.slot i]?=some (some (v.pair (x.start+i))) := by simpa using a.entry _ lt

theorem take (a : x.Drained (i+1) cells) (lt : i<x.n) : x.Drained i (cells.set! (x.slot i) none) := by
  refine ⟨by simpa using a.size,fun j live => ?_,fun j other => ?_⟩
  · by_cases here : i=j
    · subst j
      have room := a.size.symm ▸ x.inside lt
      simp [room]
    have diff : x.slot i≠x.slot j := fun eq => here (x.unique lt live eq)
    by_cases before : j<i
    · simpa [diff,before,show j<i+1 by omega] using a.entry j live
    simpa [diff,before,show ¬j<i+1 by omega] using a.entry j live
  simpa [other i lt] using a.outside _ other

theorem empty (a : x.Drained 0 cells) (lt : i<x.n) : cells[x.slot i]?.join=none := by
  rw [a.entry _ lt];rfl

end Drained
end Slice

variable (x : Entry.Needle v)

def retained (a : (moving x).Drained 0 cells) : Store :=
  { projection := v.projection
    n := (staying x).n
    cells := cells
    slot := (staying x).slot
    key := fun i => v.key ((staying x).start+i)
    value := fun i => v.value ((staying x).start+i)
    width := a.size.symm ▸ v.width
    length := by have := (staying x).last;have := v.length;have := a.size;omega
    unique := fun _ _ lo hi eq => (staying x).unique lo hi eq
    resident := fun _ low => by
      rw [a.outside _ (fun _ lt => apart x lt low)]
      exact v.resident _ ((staying x).live low)
    complete := by
      intro j live
      have off (k : Nat) (lt : k<(moving x).n) : (moving x).slot k≠j := by
        intro eq
        rw [←eq,a.empty lt] at live
        cases live
      rw [a.outside _ off] at live
      obtain ⟨i,lt,slot⟩ := v.complete _ live
      rcases either x lt with ⟨k,low,at_⟩|⟨k,low,at_⟩
      · exact (off k low (by unfold Slice.slot;rw [at_,slot])).elim
      exact ⟨k,low,by unfold Slice.slot;rw [at_,slot]⟩
    valid := fun _ low => v.valid _ ((staying x).live low)
    ordered := fun _ _ before low => v.ordered _ _ (by omega) ((staying x).live low) }

def source (a : (moving x).Drained 0 cells) (links : Linked x w) (space : v.cells.size≤v.links.size) :
    Repack.Source :=
  ⟨retained x a,w,false,fun i low =>
    ⟨by have := (staying x).inside low;rw [links.size];exact Nat.lt_of_lt_of_le this space,links.staying_ i low⟩⟩

end ViveProofs.Libraries.BTree.Divide
