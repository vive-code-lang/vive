-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Drain.Open
import Vive.Core.Reference.Library.VectorDrain.Close

namespace ViveProofs.Libraries.BinaryHeap.Drain

open Vive.Core Reference Library IndexedSort
open VectorInto (Request Cursor)

def popCode (next : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.call next [] [2, 1] []) 2 4,
   .step (.pack 0 [2]) 3 3,
   .ret true,
   .step (.pack 0 [2]) 5 5,
   .ret false]

abbrev Pop (p : Checked) (q : CheckedProc) (back : Bool) :=
  Delegate p q popCode 1 (Adapter.Implementation (VectorDrain.pop back) p)
def pop? (back : Bool) (p : Checked) (q : CheckedProc) : Option (Pop p q back) :=
  delegate p q 1 popCode 1 ((VectorInto.Query.pop back).certify? p)

def out (cap : Nat) (r : Cursor × Option Value) := #[some (owner cap r.1),r.2]

theorem pop (g : Pop p q back) (x : Request) :
    ∃ n, Returns p x.policy n (Machine.frame q (pair x)) x.mem (VectorInto.visit back x.value).2.isSome
      (out x.cap (VectorInto.visit back x.value)) x.mem := by
  have ran := g.inner.executes x
  simp only [Adapter.Call.runs,VectorDrain.pop] at ran
  generalize VectorInto.visit back x.value = r at ran ⊢
  obtain ⟨c,item⟩ := r
  let v := VectorDrain.drain x.cap c
  apply Produces.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (some (owner x.cap x.value))) ?_ rfl
  refine Records.unpack (g.body.site 0) [VectorDrain.drain x.cap x.value] rfl ?_
  refine At.call g.target (g.body.site 1) (fun b => (b.set 2 (some v)).set 1 item) ran rfl (restore_pair rfl) ?_
  cases item with
  | some a =>
    refine Records.pack (g.body.site 2) [v] rfl ?_
    exact At.finish (g.body.site 3) (out x.cap (c,some a)) rfl ⟨rfl,rfl,rfl⟩
  | none =>
    refine Records.pack (g.body.site 4) [v] rfl ?_
    exact At.finish (g.body.site 5) (out x.cap (c,none)) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Drain
