-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Probe

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

open Resident (dropRef)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)
variable {t : Node v a l h} (cut : x.Cut k) (down : Descend p pol q m x k t)
  (stop : k ≤ h) (saved : x.points l h c)

include g cut

include down stop saved in
private theorem scan (i : Nat) (low : i ≤ t.count) (left : t.left i ≤ k) (s : Bank) :
    PC p pol q m x k 10 (node x t i c s) := by
  have size : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  refine At.lt (g.body.site 10) (Nat.lt_of_le_of_lt low size) size rfl rfl ?_ ?_
  · intro active
    exact probe g cut down saved active left (scan (i+1) active) s
  · intro done
    exact choose g down low ⟨left,by simp [Node.right,done,stop]⟩ saved s
termination_by t.count-i

include down in
private theorem header : Route p pol q m x k a l h := by
  intro lower upper c known s
  refine v.load (g.body.site 7) t.base t.header rfl rfl ?_
  refine At.compute (g.body.site 8) 13 (inc a) rfl ?_
  refine At.write (g.body.site 9) 14 0 rfl ?_
  exact At.rebase (scan g cut down upper known 0 (Nat.zero_le _) lower) rfl

private theorem route {depth : Nat} (tree : Tree v a l h depth) : Route p pol q m x k a l h := by
  induction tree with
  | leaf t marker empty => exact header g cut (endNode g t marker empty)
  | branch t _ _ kids ih => exact header g cut (follow g t (fun i lt => (kids i lt).nonzero) ih)

private theorem entry (valid : Valid v) (s : Bank) : PC p pol q m x k 7 (start x v.root 0 s) := by
  rcases valid with empty|⟨_,tree⟩
  · have len := cut.1
    have eq : x.answer k = none := by
      have nk := empty.2.2
      simp [Query.answer,Query.neighbor,nk,show k=0 by omega]
    refine v.eof (g.body.site 7) empty.2.1 rfl (k:=v.root.toUInt64) rfl ?_
    exact At.rebase (missing g eq) rfl
  · exact route g cut tree (Nat.zero_le _) cut.1 _ x.initial s

theorem worker (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args x none)) m (x.answer k).isSome (args x (out x k)) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=16) (s:=slots x none Bank.empty) ?_ rfl
  refine At.borrow (g.body.site 0) v.table rfl ?_
  refine At.borrow (g.body.site 1) v.entries rfl ?_
  refine At.borrow (g.body.site 2) (.word v.root.toUInt64) rfl ?_
  refine At.write (g.body.site 3) 8 v.root.toUInt64 rfl ?_
  refine dropRef (g.body.site 4) (.word v.root.toUInt64) rfl ?_
  refine At.write (g.body.site 5) 11 0 rfl ?_
  refine At.write (g.body.site 6) 12 0 rfl ?_
  exact At.rebase (entry g cut valid) rfl

omit cut in
/-- Success returns a borrow of the closest original resident. For
    an exhausted bound the result stays vacant and the map is intact. -/
theorem correct (x : Query v) (valid : Valid v) :
    ∃ fuel rank, Returns p pol fuel (Machine.frame q (args x none)) m rank.isSome (args x (binding v.toStore rank)) m ∧
      ∀ i, rank = some i ↔ x.Closest i := by
  obtain ⟨k,cut⟩ := x.exists_cut
  obtain ⟨fuel,ran⟩ := worker (m:=m) (pol:=pol) g cut valid
  exact ⟨fuel,x.answer k,ran,fun _ => cut.closest⟩

end Bound

end ViveProofs.Libraries.BTree
