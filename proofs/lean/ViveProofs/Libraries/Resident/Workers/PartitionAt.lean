-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Region
import ViveProofs.Libraries.IndexedSort.Workers.Partition

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace PartitionAt

def args (v : Window) (data : Storage) (pos lo hi : Nat) (bounds : Option (Nat × Nat)) : Slots :=
  v.childArgs data ++ #[reg lo,reg hi,reg pos,bounds.bind fun lr => reg lr.1,bounds.bind fun lr => reg lr.2]

def result (v : Window) (pos lo hi : Nat) (key : Value) (data : Storage) (m : Memory) : Post := fun ok out after =>
  ∃ t b, ok = b.isSome ∧ out = args v t pos lo hi b ∧ after = m ∧ v.Valid t ∧ Edits lo hi (v.read data) (v.read t) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => Split v.order key lo l r hi (v.read t)

private def layout (g : Engine p) (w : Window) : Mutable.PartitionLayout p w.receiver where
  target := g.partitionAt
  cmp := g.compareAt
  move := g.swapAt
  site i := by
    change g.partitionAt.proc.code[0+i]? = _
    rw [Nat.zero_add,g.partitionAt_.site]
    rfl

theorem run {v : Window} (g : Engine p) (a : g.Accepts v) (ready : v.Valid data)
    (hi_ : hi ≤ v.n) (inside : Within lo hi pos) :
    Produces p pol (Machine.frame g.partitionAt.proc (args v data pos lo hi none)) m
      (result v pos lo hi (v.read data pos) data m) := by
  have high := inside.2
  cases hi with
  | zero => omega
  | succ last =>
    have bound : last < v.n := by omega
    have tail := Mutable.Partition.place (pol := pol) (v := v.mutable m) (layout g v) (v.access a) ready bound inside
    refine beginWorker g.partitionAt_ (tail Bank.empty) ?_
    simp only [args,Window.childArgs,Window.args,Array.toList_append]
    rfl

end PartitionAt
end ViveProofs.Libraries.Resident
