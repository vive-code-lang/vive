-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Kernel
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable.Direction

open IndexedSort.Direction (Way Classified)

def args (v : Window) (xs : Storage) (b : Option Way) : Slots :=
  #[v.slice xs,v.policyRef,reg v.n,b.bind (word ∘ IndexedSort.Direction.code)]

def result (v : Window) (xs : Storage) (m : Memory) : Post := fun ok out t =>
  ∃ b, ok = b.isSome ∧ out = args v xs b ∧ t = m ∧
    match b with
    | none => v.mayRefuse
    | some way => Classified v.order (v.read xs) v.n way

theorem run {v : Window} (g : Layout p q) (a : g.engine.Accepts v) (ready : v.Valid xs) :
    Produces p pol (Machine.frame g.direction.proc (args v xs none)) m (result v xs m) := by
  let s : IndexedSort.Direction.Scan Value := ⟨v.slice xs,v.n,v.sized,v.order,v.read xs,v.mayRefuse⟩
  have comparison : s.Compares v.policyRef g.engine.child.shared pol m := by
    intro i j left right
    obtain ⟨cost,r,ran,reply⟩ := g.engine.child.view_.compares a pol m xs ready i j left right
    refine ⟨cost,r,ran,?_⟩
    cases r <;> exact reply
  exact IndexedSort.Direction.Scan.run (ctx := v.policyRef) (v := s) (cmp := g.engine.child.shared) g.direction_ comparison

end Unstable.Direction

end ViveProofs.Libraries.Resident
