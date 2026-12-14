-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Clone.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Clone

open Cursor (Replica Copied)
open Resident.KeySort.Planning (identity)
open Resident.Stable.Scratch (retire)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (g : Layout p q) (ok : Ready v x s)
include g ok

private theorem empty_ (no : ¬x.live) : PC p pol q m v x s 3 m (bank v x s) := by
  let left := Cursor.Empty.fresh_ m
  let right := Cursor.Empty.fresh_ (identity m)
  let out := Paths.mk left right
  have valid : Response v x s pol m (some out) (identity (identity m)) := by
    have a : Issued pol m 0 left (identity m) := ⟨.empty,.refl _⟩
    have b : Issued pol (identity m) 0 right (identity (identity m)) := ⟨.empty,.refl _⟩
    refine ⟨?_,fun _ _ => ⟨ok.lower,ok.upper,fun l => (no l).elim,fun l => (no l).elim⟩,fun _ _ l => (no l).elim⟩
    simp only [demand,no,↓reduceIte]
    exact .complete a b
  obtain ⟨_,a⟩ := Cursor.Empty.side (p:=p) (pol:=pol) (m:=m) g.empty_
  obtain ⟨_,b⟩ := Cursor.Empty.side (p:=p) (pol:=pol) (m:=identity m) g.empty_
  refine At.call g.blank (g.body.site 3) (·.set 4 (some left.value)) a rfl (restore_set rfl) ?_
  refine At.call g.blank (g.body.site 4) (·.set 5 (some right.value)) b rfl (restore_set rfl) ?_
  refine At.set (g.body.site 5) (ticket v x false).toUInt64 rfl ?_
  refine At.set (g.body.site 6) (ticket v x true).toUInt64 rfl ?_
  refine Records.pack (g.body.site 7) (pathFields v x out) rfl ?_
  refine Records.pack (g.body.site 8) (pathFields v x s) rfl ?_
  exact At.finish (g.body.site 9) (args v x s (some out)) rfl ⟨some out,rfl,rfl,valid⟩

private theorem active (lt : x.live) : PC p pol q m v x s 10 m (bank v x s) := by
  have front := ok.front lt
  have back := ok.back lt
  have l : demand x s false = s.front.path.size := by simp [demand,lt,Paths.side]
  have r : demand x s true = s.back.path.size := by simp [demand,lt,Paths.side]
  obtain ⟨_,t,mid,left,ls⟩ := Replica.worker (p:=p) (pol:=pol) (m:=m) g.replica s.front front.ready.stack.index.2 front.ready.fits
  refine At.call g.copy (g.body.site 10) (·.set 8 (t.map Tape.value)) left rfl (restore_set rfl) ?_
  cases t with
  | none =>
    have miss : Staged pol m (demand x s false) (demand x s true) none mid := by
      rw [l]; exact .noFront (rejected (ls.available front))
    exact lost g false miss
  | some a =>
    obtain ⟨_,t,mem,right,rs⟩ := Replica.worker (p:=p) (pol:=pol) (m:=mid) g.replica s.back back.ready.stack.index.2 back.ready.fits
    refine At.call g.copy (g.body.site 11) (·.set 9 (t.map Tape.value)) right rfl (restore_set rfl) ?_
    have left_ := ls.available front
    have right_ := rs.available back
    cases t with
    | none =>
      have denied : Staged pol m (demand x s false) (demand x s true) none (retire a.path mem) := by
        rw [l,r]; exact .noBack (issued left_) (rejected right_)
      refine drop (g.body.site 20) a rfl ?_
      exact lost g true denied
    | some b =>
      have valid : Response v x s pol m (some ⟨a,b⟩) mem := by
        refine ⟨?_,?_,?_⟩
        · rw [l,r]; exact .complete (issued left_) (issued right_)
        · intro _ eq; cases Option.some.inj eq
          exact ⟨ok.lower,ok.upper,fun _ => left_.next,fun _ => right_.next⟩
        · intro _ eq _; cases Option.some.inj eq
          exact ⟨replicated ls,replicated rs⟩
      refine At.set (g.body.site 12) (ticket v x false).toUInt64 rfl ?_
      refine At.set (g.body.site 13) (ticket v x true).toUInt64 rfl ?_
      refine Records.pack (g.body.site 14) (pathFields v x ⟨a,b⟩) rfl ?_
      refine Records.pack (g.body.site 15) (pathFields v x s) rfl ?_
      exact At.finish (g.body.site 16) (args v x s (some ⟨a,b⟩)) rfl ⟨some ⟨a,b⟩,rfl,rfl,valid⟩

theorem worker : ∃ cost out mem, Returns p pol cost (Machine.frame q (args v x s none)) m out.isSome
    (args v x s out) mem ∧ Response v x s pol m out mem := by
  have has : ticket v x false = 0 ↔ ¬x.live := by
    by_cases h : x.live <;> simp [ticket,Interval.pick,handle,h]
  have proof : Produces p pol (Machine.frame q (args v x s none)) m (post v x s pol m) := by
    let a := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v x s))
    refine Produces.start g.body (n:=16) (s:=a) ?_ rfl
    refine Records.unpack (g.body.site 0) (pathFields v x s) rfl ?_
    refine At.set (g.body.site 1) (ticket v x false).toUInt64 rfl ?_
    refine testZero (g.body.site 2) (ticket_fits ok.upper false) rfl (fun z => empty_ g ok (has.mp z)) ?_
    intro yes; apply active g ok
    rw [Ne,has] at yes
    exact Classical.byContradiction yes
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end Clone

end Range

end ViveProofs.Libraries.BTree
