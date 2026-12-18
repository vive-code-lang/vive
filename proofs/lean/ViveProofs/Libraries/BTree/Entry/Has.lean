-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Worker
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry.Has

def code (lookup : String) : List Instr :=
  [.step (.call lookup [] [0,1,3] []) 1 3,
   .step (.scalar 2 (.boolSet true)) 2 2,
   .ret true,
   .step (.scalar 2 (.boolSet false)) 4 4,
   .ret true]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 1 (fun t => GetPair.Slot.Layout p t key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) :=
  delegate p q 0 code 1 (fun t => GetPair.Slot.inspect p t key)

def args (x : Needle v) (b : Option Value) := GetPair.args v x.needle b
abbrev tag (v : Bool) := if v then (1 : UInt64) else 0

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n, Returns p pol n (Machine.frame q (args x none)) m true (args x (word (tag x.rank.isSome))) m := by
  obtain ⟨_,ran⟩ := GetPair.Slot.worker (m:=m) (pol:=pol) g.inner x.toLookup ok
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=GetPair.slots x.toLookup none Bank.empty) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 3 (GetPair.Slot.value v x.rank)) ran rfl
    (restore_set rfl) ?_
  cases x.rank with
  | none =>
    refine At.write (g.body.site 3) 2 0 rfl ?_
    exact At.finish (g.body.site 4) (args x (word 0)) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    refine At.write (g.body.site 1) 2 1 rfl ?_
    exact At.finish (g.body.site 2) (args x (word 1)) rfl ⟨rfl,rfl,rfl⟩

namespace Set

def code (contains : String) : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,
   .step (.call contains [] [3,1,2] []) 3 3,
   .ret true,
   .step (.endLoans [3]) 2 2]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 1 (fun t => Has.Layout p t key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) :=
  delegate p q 1 code 1 (fun t => Has.inspect p t key)

def args (x : Needle v) (b : Option Value) := #[ref (.record [v.object]),ref x.needle,b]

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n, Returns p pol n (Machine.frame q (args x none)) m true (args x (word (tag x.rank.isSome))) m := by
  obtain ⟨_,ran⟩ := Has.worker (pol:=pol) (m:=m) g.inner x ok
  let ans := word (tag x.rank.isSome)
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (ref (.record [v.object]))).set 1 (ref x.needle)) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 2 ans) ran rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 3) 3 rfl ?_
  exact At.finish (g.body.site 2) (args x ans) rfl ⟨rfl,rfl,rfl⟩

end Set
end Entry.Has
end ViveProofs.Libraries.BTree
