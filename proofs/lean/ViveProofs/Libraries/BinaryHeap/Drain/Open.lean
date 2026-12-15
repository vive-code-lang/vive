-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Open
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.IndexedSort.Records
import ViveProofs.Libraries.BinaryHeap.Storage

namespace ViveProofs.Libraries.BinaryHeap.Drain

open Vive.Core Reference Library IndexedSort
open VectorInto (Cursor Request Start)

def openCode (drain : String) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.unpack 0 [2]) 2 2,
   .step (.len 3 2) 3 3,
   .step (.call drain [] [2, 5, 3, 4] []) 4 6,
   .step (.pack 1 [4]) 5 5,
   .ret true,
   .step (.pack 0 [2]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q openCode 4 (Adapter.Implementation VectorDrain.begin_ p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 3 openCode 4 (VectorDrain.begin? p)

def owner (cap : Nat) (c : Cursor) := Value.record [VectorDrain.drain cap c]
def initial (x : Start) := #[some (object x.cap x.value),none]
def opened (x : Start) := #[none,some (owner x.cap (.start x.value))]
def pair (x : Request) := #[some (owner x.cap x.value),none]

private def whole (x : Start) (fit : x.value.size<UInt64.size) : Rearrange.Input :=
  ⟨x.cap,x.value.toList,by simpa using fit,0,x.value.size.toUInt64,x.mem,x.policy⟩

private theorem full (x : Start) (fit : x.value.size<UInt64.size) :
    VectorDrain.begin_ (whole x fit) =
      ⟨#[some (.buffer x.cap x.value),reg 0,reg x.value.size,none],x.mem,x.policy,x.value.size,true,
       #[none,reg 0,reg x.value.size,some (VectorDrain.drain x.cap (.start x.value))],x.mem⟩ := by
  simp [VectorDrain.begin_,whole,Rearrange.Input.valid,VectorDrain.cursor,VectorDrain.selected,VectorDrain.outside,
    UInt64.toNat_ofNat_of_lt' fit,Rearrange.between,Vive.Core.Compaction.start,reg,word]

theorem start (g : Layout p q) (x : Start) (fit : x.value.size<UInt64.size) :
    ∃ n, Returns p x.policy n (Machine.frame q (initial x)) x.mem true (opened x) x.mem := by
  have ran := g.inner.executes (whole x fit)
  rw [full] at ran
  let v := VectorDrain.drain x.cap (.start x.value)
  apply Produces.returns
  refine Produces.start g.body (n:=6) (s:=Bank.empty.set 0 (some (object x.cap x.value))) ?_ rfl
  refine At.write (g.body.site 0) 5 0 rfl ?_
  refine Records.unpack (g.body.site 1) [.buffer x.cap x.value] rfl ?_
  refine At.write (g.body.site 2) 3 x.value.size.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 3) (fun b => (b.set 2 none).set 4 (some v)) ran rfl (restore_pair rfl) ?_
  refine Records.pack (g.body.site 4) [v] rfl ?_
  exact At.finish (g.body.site 5) (opened x) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Drain
