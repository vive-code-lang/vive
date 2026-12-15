-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Model
import ViveProofs.Libraries.BTree.Bound.Position

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

def within (x : Entry.Needle v) (lo : Nat) (r : Row) (i : Nat) :=
  lo+r.start i ≤ x.place ∧ x.place ≤ lo+r.stop i

/-- A tied separator is the upper endpoint of the child
    immediately to its left. Count that child's whole interval. -/
private theorem choose {t : Node v a lo hi} (trace : Locate.Trace t x.needle t.count 0 i slot)
    (start : lo≤x.place) (stop : x.place≤hi) : i≤t.count ∧ t.inside_ i x.place := by
  have result := Locate.match_ x.cut trace start stop
  cases result with
  | gap edge span => exact ⟨edge,span⟩
  | equal live tied =>
    have yes := (x.exact_ _).mpr ⟨(t.points live).rank,tied⟩
    have edge := Nat.le_of_lt live
    have eq : x.place=t.right i := by rw [Search.place x yes,Node.right,if_pos live]
    rw [eq]
    exact ⟨edge,(t.between edge).2.1,Nat.le_refl _⟩

theorem scan (g : Layout p q v.projection) (b : Block v.nodes a h r) (s : Binds v.toStore lo r.slots)
    (range : lo≤x.place ∧ x.place≤lo+r.slots.length)
    (next : ∀ i, i≤r.count → within x lo r i → Runs p pol q m x 19 (page x n up a r.count i)) :
    Runs p pol q m x 13 (active x n up a) := by
  let t := node b s
  obtain ⟨_,i,key,run,trace⟩ := Locate.worker (pol:=pol) (m:=m) (t:=t) g.compare x.ready (Nat.le_refl _)
  obtain ⟨edge,span⟩ := choose (x:=x) trace range.1 range.2
  have low : i≤r.count := edge
  obtain ⟨l,z⟩ := bounds b s low
  have hit : within x lo r i := by
    unfold within
    rw [←l,←z];exact span
  have := b.hdr.positive
  have := b.hdr.size
  have := v.words
  intro frame
  refine testZero (i:=a) (g.body.site 13) (by omega) rfl (by omega) ?_
  intro _
  refine v.load (g.body.site 14) (i:=a) (by omega) b.hdr.count rfl rfl ?_
  refine At.clear (g.body.site 15) 13 rfl ?_
  refine At.clear (g.body.site 16) 14 rfl ?_
  refine At.call g.locate (g.body.site 17) (fun s => (s.set 13 (reg i)).put 14 (Locate.bit key.isSome)) run rfl (restore_pair rfl) ?_
  refine At.bin (g.body.site 18) (IndexedSort.subtract low) rfl ?_
  exact At.rebase (next i low hit) rfl

end ViveProofs.Libraries.BTree.Divide.Count
