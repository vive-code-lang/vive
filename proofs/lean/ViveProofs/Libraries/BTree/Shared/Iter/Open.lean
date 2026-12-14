-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Set.Open
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

/-- The second field counts the unread ranks of the first field. -/
def image (v : Arena) (x : Interval) (s : Paths) := Value.record [Range.image v x s,.word x.length.toUInt64]
def result (v : Arena) (x : Interval) (s : Option Paths) := s.map (image v x)
def args (v : Arena) (x : Interval) (s : Paths) (out : Option Value) := #[ref v.object,some (image v x s),out]

namespace Create

def code (length open_ : String) : List Instr :=
  [.step (.call open_ [] [0, 2] []) 1 5,
   .step (.call length [] [0, 3] []) 2 4,
   .step (.pack 1 [2, 3]) 3 3,
   .ret true,
   .step (.drop 2) 5 5,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  length : Target p
  both : Target p
  body : Body q (code length.name both.name) 2
  count : Body length.proc Length.code 1
  open_ : Range.All.Layout p both.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let b ← target p q 0
  let a ← target p q 1
  return ⟨a,b,(← body? q (code a.name b.name) 2).down,(← body? a.proc Length.code 1).down,← Range.All.inspect p b.proc⟩

def args (v : Arena) (t : Option Paths) := #[ref v.object,Iter.result v (All.whole v) t]

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (args v none)) m s.isSome (args v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,run_,grant⟩ := Range.All.worker (m:=m) (pol:=pol) g.open_ tree
  let x := All.whole v
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v none)) m s.isSome (args v s) mem := by
    apply Produces.returns
    refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
    refine At.call g.both (g.body.site 0) (·.set 2 (Range.result v x s)) run_ rfl (restore_set rfl) ?_
    cases s with
    | none => exact At.finish (g.body.site 5) (args v none) rfl ⟨rfl,rfl,rfl⟩
    | some t =>
      obtain ⟨_,read_⟩ := Length.count (p:=p) (m:=mem) (pol:=pol) g.count v
      refine At.call g.length (g.body.site 1) (·.set 3 (reg v.n)) read_ rfl (restore_set rfl) ?_
      refine Records.pack (g.body.site 2) [Range.image v x t,.word v.n.toUInt64] rfl ?_
      exact At.finish (g.body.site 3) (args v (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,s,mem,ran,grant⟩

end Create

end Iter

end Shared

end ViveProofs.Libraries.BTree
