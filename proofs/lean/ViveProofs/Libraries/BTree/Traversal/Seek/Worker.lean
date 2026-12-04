-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Scan
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

def answer {v : Arena} (x : Query v) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Post := fun ok fields mem =>
  ∃ t, ok = t.isSome ∧ fields = args x k t ∧ Acquired v x.reverse k pol n m t mem

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {v : Arena} {orig : Indices} {k a l h z i : Nat} (w : Layout p q v.projection) (x : Query v)
  (cut : x.Cut k) {t : Node v a l h} {s : Tape}
variable {mem : Memory} (tree : Shape v z) (allow_ : Path.Granted pol m (needed v z) (some orig) mem)

include w allow_ in
private theorem publish : End p pol q mem x orig k (answer x k pol (needed v z) m) := by
  intro s pos u
  have ready : Current v x.reverse s k := by
    unfold Current
    rw [pos.same.size]
    exact pos.ready
  obtain ⟨_,out,done,advanced,eq⟩ := Side.worker (pol:=pol) (m:=mem) w.run_.step v s x.reverse k 0 ready
  let mid := (((base x u).set 11 none).set 12 none).set 4 (some s.value)
  refine At.advance (w.body.site 35) (ok:=true) (t:=mid) (after:=mem) rfl ?_
  refine At.write (w.body.site 36) 5 0 rfl ?_
  refine At.call w.run_.side (w.body.site 37) (fun b => (b.set 4 (some out.value)).set 5 (reg (handleAt v x.reverse k)))
    done rfl (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
  refine Resident.dropRef (w.body.site 38) v.table rfl ?_
  exact At.finish (w.body.site 39) (args x k out) rfl ⟨some out,rfl,rfl,.available allow_ (pos.same.trans eq) advanced⟩

include w cut tree allow_ in
private theorem begin_ (u : Bank) :
    PC p pol q 5 mem (state x v.root ⟨orig,0⟩ u) (answer x k pol (needed v z) m) := by
  have fit : orig.size < UInt64.size := allow_.size ▸ fits v tree
  let start : Tape := ⟨orig,0⟩
  have made : Position x orig start 0 v.n z := ⟨⟨.refl _,init_ready orig fit⟩,init_room orig allow_.size⟩
  have goal := publish (k:=k) w x allow_
  rcases tree with zero|t
  · have empty := zero.2.2.1
    have bound := cut.1
    have here : rest x.reverse 0 v.n = k := by simp [rest,empty,show k = 0 by omega]
    refine testZero (i:=v.root) (w.body.site 5) (by rw [zero.1]; decide) rfl (fun _ => ?_) (fun no => (no zero.1).elim)
    refine At.clear (w.body.site 43) 7 rfl (At.jump (w.body.site 44) ?_)
    exact At.rebase (goal start (here ▸ made.toPreparedAt)) rfl
  · have small : v.root < UInt64.size := by
      cases t with
      | leaf node _ _ | branch node _ _ _ => exact Nat.lt_trans node.base v.words
    refine testZero (w.body.site 5) small rfl (fun no => (t.nonzero no).elim) (fun _ => ?_)
    exact walk w x cut goal t (Nat.zero_le _) cut.1 start made u

include w cut tree in
theorem worker : ∃ fuel out mem, Returns p pol fuel (Machine.frame q (args x k none)) m out.isSome (args x k out) mem ∧
    Acquired v x.reverse k pol (needed v z) m out mem := by
  have ran : Produces p pol (Machine.frame q (args x k none)) m (answer x k pol (needed v z) m) := by
    obtain ⟨_,read⟩ := Nodes.worker (p:=p) (pol:=pol) (m:=m) w.alloc.fields v
    obtain ⟨_,path,mem,get,claim⟩ := Path.worker (p:=p) (pol:=pol) (m:=m) w.alloc.allocate v tree
    let s := public_ x Bank.empty
    have header : args x k none ++ Array.replicate 12 none = packed 18 s := by
      apply initialSlots (n:=6) (args x k none) s rfl _ 12
      intro i le
      simp [s,public_,Bank.set,Bank.put,Bank.empty,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,show 3≠i by omega]
    refine Produces.start w.body (n:=18) (s:=s) ?_ header
    refine At.call w.alloc.nodes (w.body.site 0) (fun u => (u.set 6 (ref v.table)).set 9 (reg v.root)) read rfl
      (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.call w.alloc.path (w.body.site 1) (·.set 11 (path.bind Indices.slot)) get rfl
      (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    cases path with
    | none =>
      refine Resident.dropRef (w.body.site 41) v.table rfl ?_
      exact At.finish (w.body.site 42) (args x k none) rfl ⟨none,rfl,rfl,.unavailable claim⟩
    | some d =>
      refine At.borrow (w.body.site 2) v.entries rfl ?_
      refine At.write (w.body.site 3) 12 0 rfl ?_
      refine At.write (w.body.site 4) 13 0 rfl ?_
      exact At.rebase (begin_ w x cut tree claim) rfl
  obtain ⟨n,_,_,t,proof,out,rfl,rfl,done_⟩ := ran
  exact ⟨n,out,t,proof,done_⟩

end Seek

end Traversal

end ViveProofs.Libraries.BTree
