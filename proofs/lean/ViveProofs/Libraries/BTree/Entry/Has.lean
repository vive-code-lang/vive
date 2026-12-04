-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Find.Worker
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Has

def code (find : String) : List Instr :=
  [.step (.unpack 0 [4, 5, 6, 7, 8, 9, 10, 11]) 1 1,
   .step (.set 12 (.lit 0)) 2 2,
   .step (.set 13 (.lit 0)) 3 3,
   .step (.set 14 (.lit 0)) 4 4,
   .step (.borrow 3 1 ⟨false,[]⟩) 5 5,
   .step (.call find [] [4, 5, 3, 7, 12, 13, 14] []) 11 13,
   .step (.set 2 (.lit 1)) 7 7,
   .jump 9,
   .step (.set 2 (.lit 0)) 9 9,
   .step (.pack 0 [4, 5, 6, 7, 8, 9, 10, 11]) 10 10,
   .ret true,
   .step (.endLoans [3]) 12 12,
   .jump 6,
   .step (.endLoans [3]) 14 14,
   .jump 8]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  find : Target p
  body : Body q (code find.name) 12
  findJob : Find.Layout p find.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let find ← target p q 5
  let body ← body? q (code find.name) 12
  return ⟨find,body.down,
    ← Find.inspect p find.proc key⟩

def args (x : Needle v) (b : Option Value) := #[some v.object,some x.needle,b]
abbrev tag (v : Bool) := if v then (1 : UInt64) else 0

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n, Returns p pol n (Machine.frame q (args x none)) m true (args x (word (tag x.rank.isSome))) m := by
  obtain ⟨_,b,a,i,hit,ran,res⟩ := Find.worker (m:=m) (pol:=pol) g.findJob x ok
  rw [←res.happens]
  let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
  apply StructuralKeys.Owned.returns
  have initial := Traversal.initialSlots (n:=3) (args x none) u rfl (by
    intro j h; simp [u,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]) 12
  refine Produces.start g.body (n:=15) (s:=u) ?_ initial
  refine Records.unpack (g.body.site 0) (Replace.original v) rfl ?_
  refine At.write (g.body.site 1) 12 0 rfl ?_
  refine At.write (g.body.site 2) 13 0 rfl ?_
  refine At.write (g.body.site 3) 14 0 rfl ?_
  refine At.borrow (g.body.site 4) x.needle rfl ?_
  refine At.call g.find (g.body.site 5) (fun s => ((s.set 12 (reg a)).set 13 (reg i)).put 14 hit) ran rfl
    (by exact Nat.le_refl 7) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
  cases b
  · refine At.clear (g.body.site 13) 3 rfl (At.jump (g.body.site 14) ?_)
    refine At.write (g.body.site 8) 2 0 rfl ?_
    refine Records.pack (g.body.site 9) (Replace.original v) rfl ?_
    exact At.finish (g.body.site 10) (args x (word 0)) rfl ⟨rfl,rfl,rfl⟩
  · refine At.clear (g.body.site 11) 3 rfl (At.jump (g.body.site 12) ?_)
    refine At.write (g.body.site 6) 2 1 rfl (At.jump (g.body.site 7) ?_)
    refine Records.pack (g.body.site 9) (Replace.original v) rfl ?_
    exact At.finish (g.body.site 10) (args x (word 1)) rfl ⟨rfl,rfl,rfl⟩

namespace Set

def code (contains : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.call contains [] [3, 1, 2] []) 2 4,
   .step (.pack 0 [3]) 3 3,
   .ret true,
   .step (.pack 0 [3]) 5 5,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  contains : Target p
  body : Body q (code contains.name) 1
  containsJob : Has.Layout p contains.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let contains ← target p q 1
  let body ← body? q (code contains.name) 1
  return ⟨contains,body.down,
    ← Has.inspect p contains.proc key⟩

def args (x : Needle v) (b : Option Value) := #[some (.record [v.object]),some x.needle,b]

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n, Returns p pol n (Machine.frame q (args x none)) m true (args x (word (tag x.rank.isSome))) m := by
  obtain ⟨_,run_⟩ := Has.worker (pol:=pol) (m:=m) g.containsJob x ok
  let ans := word (tag x.rank.isSome)
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (some (.record [v.object]))).set 1 (some x.needle)) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  refine At.call g.contains (g.body.site 1) (·.set 2 ans) run_ rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  refine Records.pack (g.body.site 2) [v.object] rfl ?_
  exact At.finish (g.body.site 3) (args x ans) rfl ⟨rfl,rfl,rfl⟩

end Set

end Has

end Entry

end ViveProofs.Libraries.BTree
