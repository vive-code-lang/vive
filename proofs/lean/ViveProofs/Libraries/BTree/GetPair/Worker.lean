-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Linear

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace GetPair

open Resident (dropRef)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {v : Arena} {x : Lookup v}
  {a l h i : Nat} (g : Layout p q v.projection) {t : Node v a l h}

include g

private theorem header (down : Descend p pol q m x t) : Route p pol q m x a l h := by
  intro part s
  have width : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  refine v.load (g.body.site 6) t.base t.header rfl rfl ?_
  refine At.write (g.body.site 7) 9 0 rfl ?_
  refine testZero (g.body.site 8) width rfl ?_ ?_
  · intro zero
    exact At.rebase (down _ (Nat.zero_le _) (x.emptyNode part zero)) rfl
  · intro nz
    exact At.rebase (last g down nz part) rfl

private theorem route {depth : Nat} (tree : Tree v a l h depth) : Route p pol q m x a l h := by
  induction tree with
  | leaf t marker empty => exact header g (leaf g t marker empty)
  | branch t _ _ kids ih => exact header g (follow g t (fun i lt => (kids i lt).nonzero) ih)

private theorem entry (valid : Valid v) (s : Bank) : PC p pol q m x 6 (start x v.root s) := by
  rcases valid with empty|⟨_,tree⟩
  · refine v.eof (g.body.site 6) empty.2.1 rfl (k:=v.root.toUInt64) rfl ?_
    exact At.rebase (missing g (x.all.empty empty.2.2.symm)) rfl
  · exact route g tree x.all s

theorem worker (x : Lookup v) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v x.needle none)) m x.rank.isSome (args v x.needle (binding v.toStore x.rank)) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=13) (s:=slots x none Bank.empty) ?_ rfl
  refine At.borrow (g.body.site 0) v.table rfl ?_
  refine At.borrow (g.body.site 1) v.entries rfl ?_
  refine At.borrow (g.body.site 2) (.word v.root.toUInt64) rfl ?_
  refine At.write (g.body.site 3) 6 v.root.toUInt64 rfl ?_
  refine dropRef (g.body.site 4) (.word v.root.toUInt64) rfl ?_
  refine At.write (g.body.site 5) 8 0 rfl ?_
  exact At.rebase (entry g valid) rfl

theorem correct (needle : Value) (ready : v.projection.Ready needle) (valid : Valid v) :
    ∃ fuel rank, Returns p pol fuel (Machine.frame q (args v needle none)) m rank.isSome (args v needle (binding v.toStore rank)) m ∧
      ∀ i, rank = some i ↔ i < v.n ∧ v.Tied needle i := by
  obtain ⟨x,rfl⟩ := Lookup.exists_ v needle ready
  obtain ⟨fuel,ran⟩ := worker (m:=m) (pol:=pol) g x valid
  exact ⟨fuel,x.rank,ran,x.exact_⟩

end GetPair

end ViveProofs.Libraries.BTree
