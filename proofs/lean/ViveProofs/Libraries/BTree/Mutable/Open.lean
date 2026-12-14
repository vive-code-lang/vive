-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.BTree.Range.All
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Open

def code (open_ length : String) : List Instr :=
  [.step (.borrow 2 0 ⟨false,[]⟩) 1 1,
   .step (.call open_ [] [2, 3] []) 2 8,
   .step (.unpack 3 [4, 5, 6, 7]) 3 3,
   .step (.call length [] [2, 8] []) 9 9,
   .step (.pack 9 [4, 5, 6, 7]) 5 5,
   .step (.pack 1 [0, 9, 8]) 6 6,
   .ret true,.ret false,
   .step (.endLoans [2]) 7 7,
   .step (.endLoans [2]) 4 4]

structure Layout (p : Checked) (q : CheckedProc) where
  both : Target p
  length : Target p
  body : Body q (code both.name length.name) 8
  open_ : Range.All.Layout p both.proc
  count : Body length.proc Length.code 1

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 1
  let b ← target p q 3
  return ⟨a,b,(← body? q (code a.name b.name) 8).down,← Range.All.inspect p a.proc,(← body? b.proc Length.code 1).down⟩

def args (v : Arena) : Option Paths → Slots
  | some s => #[none,some (iterator v (All.whole v) s)]
  | none => #[some v.object,none]
def post (v : Arena) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args v s ∧ AcquiredBoth v (All.whole v) pol m n s mem

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args v none)) m s.isSome (args v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,ran,grant⟩ := Range.All.worker (m:=m) (pol:=pol) g.open_ tree
  let x := All.whole v
  have result : ∃ n, Returns p pol n (Machine.frame q (args v none)) m s.isSome (args v s) mem := by
    apply Produces.returns
    refine Produces.start g.body (n:=10) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
    refine At.borrow (g.body.site 0) v.object rfl ?_
    refine At.call g.both (g.body.site 1) (·.set 3 (Range.result v x s)) ran rfl (restore_set rfl) ?_
    cases s with
    | none =>
      refine At.clear (g.body.site 8) 2 rfl ?_
      exact At.finish (g.body.site 7) (args v none) rfl ⟨rfl,rfl,rfl⟩
    | some t =>
      obtain ⟨_,count⟩ := Length.count (p:=p) (m:=mem) (pol:=pol) g.count v
      refine Records.unpack (g.body.site 2) (pathFields v x t) rfl ?_
      refine At.call g.length (g.body.site 3) (·.set 8 (reg v.n)) count rfl (restore_set rfl) ?_
      refine At.clear (g.body.site 9) 2 rfl ?_
      refine Records.pack (g.body.site 4) (pathFields v x t) rfl ?_
      refine Records.pack (g.body.site 5) (fields v.object v x t) rfl ?_
      exact At.finish (g.body.site 6) (args v (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := result
  exact ⟨cost,s,mem,done_,grant⟩

end Open

end Mutable

end ViveProofs.Libraries.BTree
