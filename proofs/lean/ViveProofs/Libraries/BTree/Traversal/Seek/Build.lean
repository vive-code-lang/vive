-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Scan
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

inductive Built (x : Query v) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Option Tape → Memory → Prop where
  | ready (receipt : Path.Granted pol m n (some orig) after_) (pos : PreparedAt x orig s k) :
      Built x k pol n m (some s) after_
  | unavailable (receipt : Path.Granted pol m n none after_) : Built x k pol n m none after_

def result {v : Arena} (x : Query v) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Post := fun ok vals mem =>
  ∃ t, ok = t.isSome ∧ vals = fields x t ∧ Built x k pol n m t mem

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m mem : Memory}
  {v : Arena} {orig : Indices} {k z : Nat} (w : Walk p q v.projection) (x : Query v)
  (cut : x.Cut k) (tree : Shape v z) (allow_ : Path.Granted pol m (needed v z) (some orig) mem)

include w allow_ in
private theorem publish : End p pol q mem x orig k (result x k pol (needed v z) m) := by
  intro s pos u
  refine At.set (w.body.site 27) s.used.toUInt64 rfl ?_
  exact At.finish (w.body.site 28) (fields x s) rfl ⟨some s,rfl,rfl,.ready allow_ pos⟩

include w cut tree allow_ in
private theorem begin_ (u : Bank) :
    PC p pol q 5 mem (state x v.root ⟨orig,0⟩ 0 0 u) (result x k pol (needed v z) m) := by
  have fit : orig.size < UInt64.size := allow_.size ▸ fits v tree
  let start : Tape := ⟨orig,0⟩
  have made : Position x orig start 0 v.n z := ⟨⟨.refl _,init_ready orig fit⟩,init_room orig allow_.size⟩
  have goal := publish (k:=k) w x allow_
  rcases tree with zero|t
  · have empty := zero.2.2.1
    have bound := cut.1
    have here : rest x.reverse 0 v.n = k := by simp [rest,empty,show k = 0 by omega]
    refine testZero (i:=v.root) (w.body.site 5) (by rw [zero.1]; decide) rfl (fun _ => ?_) (fun no => (no zero.1).elim)
    exact At.rebase (goal start (here ▸ made.toPreparedAt)) rfl
  · exact walk w x cut goal t (Nat.zero_le _) cut.1 start made 0 0 u

include w cut tree in
theorem build : ∃ fuel out mem, Returns p pol fuel (Machine.frame q (fields x none)) m out.isSome (fields x out) mem ∧
    Built x k pol (needed v z) m out mem := by
  have ran : Produces p pol (Machine.frame q (fields x none)) m (result x k pol (needed v z) m) := by
    obtain ⟨_,path,mem,get,claim⟩ := Path.worker (p:=p) (pol:=pol) (m:=m) w.allocate v tree
    let s := input x Bank.empty
    have init : fields x none ++ Array.replicate 12 none = packed 20 s := by
      apply initialSlots (n:=8) (fields x none) s rfl _ 12
      intro i le
      simp [s,input,Bank.set,Bank.put,Bank.empty,show 0≠i by omega,show 1≠i by omega,
        show 2≠i by omega,show 3≠i by omega,show 4≠i by omega,show 5≠i by omega]
    refine Produces.start w.body (n:=20) (s:=s) ?_ init
    refine At.call w.path (w.body.site 0) (·.set 6 (path.bind Indices.slot)) get rfl (restore_set rfl) ?_
    cases path with
    | none => exact At.finish (w.body.site 30) (fields x none) rfl ⟨none,rfl,rfl,.unavailable claim⟩
    | some d =>
      refine At.set (w.body.site 1) 0 rfl ?_
      refine At.set (w.body.site 2) v.root.toUInt64 rfl ?_
      refine At.set (w.body.site 3) 0 rfl ?_
      refine At.set (w.body.site 4) 0 rfl ?_
      exact At.rebase (begin_ w x cut tree claim) rfl
  obtain ⟨n,_,_,t,proof,out,rfl,rfl,done_⟩ := ran
  exact ⟨n,out,t,proof,done_⟩

end Seek

end Traversal

end ViveProofs.Libraries.BTree
