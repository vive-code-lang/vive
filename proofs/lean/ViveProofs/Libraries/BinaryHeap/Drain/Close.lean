-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Drain.End

namespace ViveProofs.Libraries.BinaryHeap.Drain

open Vive.Core Reference Library IndexedSort
open VectorInto (Request Sized)

def code (close : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.call close [] [2, 3] []) 2 4,
   .step (.pack 1 [3]) 3 3,
   .ret true,
   .step (.pack 0 [2]) 5 5,
   .ret false]

abbrev Finish (p : Checked) (q : CheckedProc) := Delegate p q code 2 (Adapter.Implementation VectorDrain.finish p)
abbrev Close (p : Checked) (q : CheckedProc) := Delegate p q code 2 (Adapter.Implementation VectorDrain.close p)
def finish? (p : Checked) (q : CheckedProc) := delegate p q 1 code 2 (VectorDrain.finish? p)
def close? (p : Checked) (q : CheckedProc) := delegate p q 1 code 2 (VectorDrain.close? p)

def restored (x : Request) := #[none,some (object x.cap x.value.kept)]
def closed (x : Request) (ok : Bool) := if ok then restored x else pair x

private theorem worker (t : Target p) (g : Body q (code t.name) 2) (x : Request) (ok : Bool)
    (ran : Returns p x.policy cost (Machine.frame t.proc (VectorDrain.pair x.cap x.value)) x.mem ok
      (if ok then VectorDrain.restored x.cap x.value.kept else VectorDrain.pair x.cap x.value) m) :
    ∃ n, Returns p x.policy n (Machine.frame q (pair x)) x.mem ok (closed x ok) m := by
  apply Produces.returns
  refine Produces.start g (n:=4) (s:=Bank.empty.set 0 (some (owner x.cap x.value))) ?_ rfl
  refine Records.unpack (g.site 0) [VectorDrain.drain x.cap x.value] rfl ?_
  cases ok with
  | false =>
    refine At.call t (g.site 1) id ran rfl (restore_keep rfl) ?_
    refine Records.pack (g.site 4) [VectorDrain.drain x.cap x.value] rfl ?_
    exact At.finish (g.site 5) (pair x) rfl ⟨rfl,rfl,rfl⟩
  | true =>
    let buf := Value.buffer x.cap x.value.kept
    refine At.call t (g.site 1) (fun b => (b.set 2 none).set 3 (some buf)) ran rfl (restore_pair rfl) ?_
    refine Records.pack (g.site 2) [buf] rfl ?_
    exact At.finish (g.site 3) (restored x) rfl ⟨rfl,rfl,rfl⟩

def empty (x : Request) := x.value.pending.size==0

theorem finish (g : Finish p q) (x : Sized) :
    ∃ n, Returns p x.val.policy n (Machine.frame q (pair x.val)) x.val.mem (empty x.val)
      (closed x.val (empty x.val)) x.val.mem :=
  worker g.target g.body x.val (empty x.val) (g.inner.executes x)

theorem close (g : Close p q) (x : Request) :
    ∃ n, Returns p x.policy n (Machine.frame q (pair x)) x.mem true (restored x)
      (VectorDrain.discard x.mem x.value.unread) :=
  worker g.target g.body x true (g.inner.executes x)

end ViveProofs.Libraries.BinaryHeap.Drain
