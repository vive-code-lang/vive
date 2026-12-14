-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Build

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

def answer {v : Arena} (x : Query v) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Post := fun ok fields mem =>
  ∃ t, ok = t.isSome ∧ fields = args x k t ∧ Acquired v x.reverse k pol n m t mem

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m mem : Memory}
  {v : Arena} {k z : Nat} (w : Layout p q v.projection) (x : Query v)
  (cut : x.Cut k) (tree : Shape v z)

private def received (x : Query v) (s : Tape) (u : Bank) :=
  (((public_ x u).set 6 (ref v.table)).set 9 s.path.slot).set 10 (reg s.used)

include w in
private theorem publish (allow_ : Path.Granted pol m n (some orig) mem)
    (pos : PreparedAt x orig s k) (u : Bank) :
    At p pol q 12 4 mem (received x s u) (answer x k pol n m) := by
  have ready : Current v x.reverse s k := by
    unfold Current
    rw [pos.same.size]
    exact pos.ready
  obtain ⟨_,out,done,advanced,eq⟩ := Side.worker (pol:=pol) (m:=mem) w.step v s x.reverse k 0 ready
  let mid := (((received x s u).set 9 none).set 10 none).set 4 (some s.value)
  refine At.advance (w.body.site 4) (ok:=true) (t:=mid) (after:=mem) rfl ?_
  refine At.set (w.body.site 5) 0 rfl ?_
  refine At.call w.side (w.body.site 6) (fun b => (b.set 4 (some out.value)).set 11 (reg (handleAt v x.reverse k)))
    done rfl (restore_pair rfl) ?_
  refine At.clear (w.body.site 12) 6 rfl ?_
  refine At.set (w.body.site 7) (handleAt v x.reverse k).toUInt64 rfl ?_
  exact At.finish (w.body.site 8) (args x k out) rfl ⟨some out,rfl,rfl,.available allow_ (pos.same.trans eq) advanced⟩

include w cut tree in
theorem worker : ∃ fuel out mem, Returns p pol fuel (Machine.frame q (args x k none)) m out.isSome (args x k out) mem ∧
    Acquired v x.reverse k pol (needed v z) m out mem := by
  have ran : Produces p pol (Machine.frame q (args x k none)) m (answer x k pol (needed v z) m) := by
    obtain ⟨_,out,mem,get,built⟩ := build (m:=m) (pol:=pol) w.build x cut tree
    let s := public_ x Bank.empty
    refine Produces.start w.body (n:=12) (s:=s) ?_ rfl
    refine At.borrow (w.body.site 0) v.table rfl ?_
    refine At.write (w.body.site 1) 7 v.root.toUInt64 rfl ?_
    refine At.borrow (w.body.site 2) v.entries rfl ?_
    refine At.call w.search (w.body.site 3)
      (fun b => (b.set 9 (out.bind (·.path.slot))).set 10 (out.bind (fun t => reg t.used))) get rfl (restore_pair rfl) ?_
    cases built with
    | unavailable receipt =>
      refine At.advance (w.body.site 11) (ok:=true) (t:=s.set 7 (reg v.root)) (after:=mem) rfl ?_
      exact At.finish (w.body.site 9) (args x k none) rfl ⟨none,rfl,rfl,.unavailable receipt⟩
    | ready receipt pos =>
      refine At.clear (w.body.site 10) 8 rfl ?_
      exact At.rebase (publish w x receipt pos) rfl
  obtain ⟨n,_,_,t,proof,out,rfl,rfl,done_⟩ := ran
  exact ⟨n,out,t,proof,done_⟩

end Seek

end Traversal

end ViveProofs.Libraries.BTree
