-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Descent
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)
variable {t : Node v a l h} (cut : x.Cut k) (down : Descend p pol q m x k t)

include g cut

include down in
private theorem header : Route p pol q m x k a l h := by
  intro lower upper c known s
  obtain ⟨_,i,next,ran,decision⟩ := Closest.worker (m:=m) (pol:=pol) (t:=t) g.pick cut lower upper
  refine testZero (g.body.site 4) (Nat.lt_trans t.base v.words) rfl
    (fun bad => (Nat.ne_of_gt t.addr_ bad).elim) (fun _ => ?_)
  refine At.clear (g.body.site 5) 9 rfl ?_
  refine At.clear (g.body.site 6) 10 rfl ?_
  refine At.clear (g.body.site 7) 11 rfl ?_
  refine At.clear (g.body.site 8) 12 rfl ?_
  refine At.call g.closest (g.body.site 9)
    (fun s => (((s.set 9 (reg t.count)).set 10 (reg (t.child 0))).set 11 (reg i)).set 12 (reg next))
    ran rfl (Traversal.restore_four rfl) ?_
  refine Locate.select (g.body.site 10) x.reverse rfl ?_
  refine At.bin (g.body.site 11) (Locate.edge x.reverse i) rfl ?_
  exact At.rebase (choose g down decision known) rfl

private theorem route {depth : Nat} (tree : Tree v a l h depth) : Route p pol q m x k a l h := by
  induction tree with
  | leaf t marker empty => exact header g cut (endNode g t marker empty)
  | branch t _ _ kids ih => exact header g cut (follow t (fun i lt => (kids i lt).nonzero) ih)

private theorem entry (valid : Valid v) (s : Bank) : PC p pol q m x k 4 (start x v.root 0 s) := by
  rcases valid with empty|⟨_,tree⟩
  · have len := cut.1
    have last := empty.2.2
    have here : x.points k k 0 := by
      simp [Query.points,Query.neighbor,last,show k=0 by omega]
    rw [empty.1]
    exact finish g here s
  · exact route g cut tree (Nat.zero_le _) cut.1 _ x.initial s

theorem worker (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args x none)) m (x.answer k).isSome (args x (out x k)) m := by
  apply Produces.returns
  let s := slots x none Bank.empty
  have init : args x none ++ Array.replicate 12 none = packed 17 s := by
    apply Traversal.initialSlots (n:=5) (args x none) s rfl _ 12
    intro i le
    simp [s,slots,Bank.set,Bank.put,Bank.empty,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,show 3≠i by omega]
  refine Produces.start g.body (n:=17) (s:=s) ?_ init
  refine At.borrow (g.body.site 0) v.table rfl ?_
  refine At.borrow (g.body.site 1) v.entries rfl ?_
  refine At.write (g.body.site 2) 7 v.root.toUInt64 rfl ?_
  refine At.set (g.body.site 3) 0 rfl ?_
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
