-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Get

def code (read : String) : List Instr :=
  [.step (.call read [] [0, 1, 3] []) 1 4,
   .step (.borrow 2 3 ⟨true,[1]⟩) 2 2,
   .step (.drop 3) 3 3,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  target_ : Target p
  body : Body q (code target_.name) 1
  read : GetPair.Layout p target_.proc projection

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 0
  return ⟨t,(← body? q (code t.name) 1).down,← GetPair.inspect p t.proc pr⟩

def value (x : Lookup v) := x.rank.map (fun i => Value.reference (v.value i))

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Lookup v) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (GetPair.args v x.needle none)) m x.rank.isSome
      (GetPair.args v x.needle (value x)) m := by
  obtain ⟨_,ran⟩ := GetPair.worker (m:=m) (pol:=pol) g.read x valid
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=GetPair.slots x none Bank.empty) ?_ rfl
  refine At.call g.target_ (g.body.site 0) (·.set 3 (binding v.toStore x.rank)) ran rfl
    (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  unfold value
  cases x.rank with
  | none => exact At.finish (g.body.site 4) (GetPair.args v x.needle none) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    refine At.borrow (g.body.site 1) (v.value i) rfl ?_
    refine Resident.dropRef (g.body.site 2) (v.pair i) rfl ?_
    exact At.finish (g.body.site 3) (GetPair.args v x.needle (ref (v.value i))) rfl ⟨rfl,rfl,rfl⟩

end Get

end ViveProofs.Libraries.BTree
