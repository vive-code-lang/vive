-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Worker
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Get

def project (copy : Bool) (v : Value) := if copy then v else .reference v

def code (copy : Bool) (read : String) : List Instr :=
  [.step (.call read [] [0,1,3] []) 1 3,
   .step (if copy then .scalar 2 (.project 3 ⟨true,[1]⟩) else .borrow 2 3 ⟨true,[1]⟩) 4 4,
   .ret true,.ret false,.step (.endLoans [3]) 2 2]

abbrev Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (copy : Bool) :=
  Delegate p q (code copy) 1 (fun t => GetPair.Layout p t k)

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (copy : Bool) :=
  delegate p q 0 (code copy) 1 (fun t => GetPair.inspect p t k)

theorem worker {v : Arena} (g : Layout p q v.projection copy) (x : Lookup v) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (GetPair.args v x.needle none)) m x.rank.isSome
      (GetPair.args v x.needle (x.rank.map fun i => project copy (v.value i))) m := by
  obtain ⟨_,ran⟩ := GetPair.worker (m:=m) (pol:=pol) g.inner x valid
  apply Produces.returns
  let s := GetPair.slots x none Bank.empty
  refine Produces.start g.body (n:=4) (s:=s) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 3 (binding v.toStore x.rank)) ran rfl (restore_set rfl) ?_
  cases x.rank with
  | none => exact At.finish (g.body.site 3) (GetPair.args v x.needle none) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    let out := project copy (v.value i)
    let filled := (s.set 3 (ref (v.pair i))).set 2 (some out)
    refine At.advance (g.body.site 1) (ok:=true) (t:=filled) (after:=m) (by cases copy <;> rfl) ?_
    refine At.clear (g.body.site 4) 3 rfl ?_
    exact At.finish (g.body.site 2) (GetPair.args v x.needle (some out)) rfl ⟨rfl,rfl,rfl⟩

end Get

end ViveProofs.Libraries.BTree
