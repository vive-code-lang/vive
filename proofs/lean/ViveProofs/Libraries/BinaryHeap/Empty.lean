-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Construction
import Vive.Core.Reference.Library.Compaction.Truncate
import ViveProofs.Libraries.BinaryHeap.Storage
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BinaryHeap.Empty

open Vive.Core Reference Library IndexedSort Compaction
open Resident (Storage)

open Reference.Library.Collection in
def plan := Bundle.contract [none] (fill [tuple [Construction.mark .buffer 0]]) [⟨.buffer,0⟩]
def zero (r : Reference.Library.Collection.Input) : Adapter.Call :=
  ⟨#[none],r.mem,r.policy,0,true,#[some (object 0 #[])],r.mem⟩
theorem exact (r) : plan.spec r = zero r := by
  rw [plan, Reference.Library.Collection.Bundle.exact]; rfl

def clearCode (truncate : String) : List Instr :=
  [.step (.set 1 (.lit 0)) 1 1,.step (.call truncate [] [0,1] []) 2 2,.ret true]
def wrapper (clear : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,.step (.call clear [] [1] []) 2 2,.step (.pack 0 [1]) 3 3,.ret true]

abbrev Clear (p : Checked) (q : CheckedProc) := Delegate p q clearCode 1 (fun q => PLift (Truncate.Certificate q))
def clear? (p : Checked) (q : CheckedProc) := delegate p q 1 clearCode 1 Truncate.read?
abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q wrapper 1 (Clear p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 wrapper 1 (clear? p)

def args (heap : Bool) (cap : Nat) (xs : Storage) := #[some (if heap then object cap xs else .buffer cap xs)]

theorem clear (g : Clear p q) (cap : Nat) (xs : Storage) :
    ∃ n, Returns p pol n (Machine.frame q (args false cap xs)) m true (args false cap #[])
      (Truncate.discard m xs.toList) := by
  have ran := Truncate.Certificate.truncate (p:=p) (policy:=pol) (m:=m) g.inner.down cap xs 0
  apply Produces.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some (.buffer cap xs))) ?_ rfl
  refine At.write (g.body.site 0) 1 0 rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 0 (some (.buffer cap #[]))) ran rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 2) (args false cap #[]) rfl ⟨rfl,rfl,rfl⟩

theorem worker (g : Layout p q) (cap : Nat) (xs : Storage) :
    ∃ n, Returns p pol n (Machine.frame q (args true cap xs)) m true (args true cap #[])
      (Truncate.discard m xs.toList) := by
  obtain ⟨_,ran⟩ := clear (pol:=pol) (m:=m) g.inner cap xs
  apply Produces.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some (object cap xs))) ?_ rfl
  refine Records.unpack (g.body.site 0) [.buffer cap xs] rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (some (.buffer cap #[]))) ran rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 2) [.buffer cap #[]] rfl ?_
  exact At.finish (g.body.site 3) (args true cap #[]) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Empty
