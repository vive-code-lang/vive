-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Region
import ViveProofs.Libraries.IndexedSort.Workers.Pivot

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Pivot

def args (v : Window) (data : Storage) (x y z : Nat) (choice : Option Nat) : Slots :=
  v.childArgs data ++ #[reg x,reg y,reg z,choice.bind reg]

def result (v : Window) (data : Storage) (x y z : Nat) (m : Memory) : Post :=
  Mutable.Pivot.result v.receiver (v.mutable m) data x y z

private def layout (g : Engine p) (w : Window) : Mutable.Pivot.Layout p w.receiver where
  pivot := g.pivot
  cmp := g.compareAt
  site i := by
    change g.pivot.proc.code[0+i]? = _
    rw [Nat.zero_add,g.pivot_.site]
    rfl

variable {v : Window} (g : Engine p) (a : g.Accepts v) (ready : v.Valid data) (high : z < v.n)

include a ready high in
theorem run (left : x < v.n) (right : y < v.n) :
    Produces p pol (Machine.frame g.pivot.proc (args v data x y z none)) m (result v data x y z m) := by
  have run_ := Mutable.Pivot.run (pol := pol) (v := v.mutable m) (layout g v) (v.access a) ready high left right
  exact Produces.start g.pivot_ (run_ Bank.empty) rfl

end Pivot
end ViveProofs.Libraries.Resident
