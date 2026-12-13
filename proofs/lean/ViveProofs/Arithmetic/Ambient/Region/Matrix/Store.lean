-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Access
import ViveProofs.Arithmetic.Ambient.Region.Matrix.Frames

/-!
The outer branch and row write are actual reference steps. The continuation sees all previous writes, including writes to another view of the same backing region.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Matrix

open Vive Core Reference
open Reference.Ambient.Region (Plan Point Atom Rule)
open Reference.Ambient.Region.Matrix (Map Code Prefix Ready)
open Provider (Execution)
variable {d : Map} {p : Checked} {q : CheckedProc} {x : Reference.Ambient.Region.Input} {pt : Point d.inner} {s : Slots}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Prefix d p q)

theorem branch (h : State pt q s d.inner.bound) :
    Sees p policy oracle q code.head s pt.x.mem st res mem last ↔
      Sees p policy oracle q (if pt.x.row < pt.x.words 2 then code.yes else code.no) s pt.x.mem st res mem last := by
  have step : Machine.advance p policy ⟨q,code.head,s⟩ [] pt.x.mem =
      .ok (.next ⟨q,if pt.x.row < pt.x.words 2 then code.yes else code.no,s⟩ [] pt.x.mem) := by
    simp [Machine.advance,code.decision,Map.test,runOp,word (position code h),word (limit code h),
      Vive.Core.IR.Cmp.eval,bind,Except.bind,pure,Except.pure]
  exact same (fun _ _ _ _ => Execution.after step)

private theorem writes (h : State pt q s d.values) (safe : Ready d pt.x) (lt : pt.x.row < pt.x.words 2) :
    Machine.advance p policy ⟨q,code.write,s⟩ [] pt.x.mem =
      .ok (.next ⟨q,code.resume,s⟩ [] (d.write pt.x pt.value)) := by
  have addr := h.known (d.dest,Atom.resultOffset d.layout.bytes.toUInt64) (.head _)
  have bits := h.known (d.bits,Atom.carrier) (.tail _ (.head _))
  have kept : State pt q s d.inner.bound := ⟨h.size,fun _ used => h.known _ (.tail _ (.tail _ (.tail _ used)))⟩
  simp only [Atom.eval] at addr bits
  have op := RepeatedStores.run_store_field (policy := policy) (m := pt.x.mem) (byteView (destination code kept))
    (word addr) (word bits) (safe.store _ lt).1 (safe.width _) (safe.store _ lt).2.1
  simp [Machine.advance,code.store,Map.store,op,Map.write,Map.offset,bind,Except.bind,pure,Except.pure]

theorem saved (h : State pt q s d.inner.invariant) (safe : Ready d pt.x) (lt : pt.x.row < pt.x.words 2) :
    ∃ t, State (d.inner.start (d.next pt.x pt.value)) q t d.inner.bound ∧
      (Sees p policy oracle q code.cycle.done s pt.x.mem st res mem last ↔
        Sees p policy oracle q code.head t (d.write pt.x pt.value) st res mem last) := by
  obtain ⟨v,vs,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.address
    (by simpa [Safe,Map.locate,Rule.ready] using (safe.store _ lt).2.2) h
  have kept : State pt q v d.record := ⟨vs.size,fun _ used => vs.known _ (.tail _ (.tail _ used))⟩
  have next := after_store (d.write pt.x pt.value) kept
  obtain ⟨t,ts,tail⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.advance
    (by simp [Safe,Rule.ready]) next
  refine ⟨t,advanced code.captured ts,?_⟩
  change Same p policy oracle q (d.write pt.x pt.value) code.resume v code.head t at tail
  rw [same path,← same tail]
  unfold Sees At
  simp only [Execution.after (writes code vs safe lt),Provider.After]

theorem finish (code : Code d p q) (h : State pt q s d.inner.bound) :
    Sees p policy oracle q code.no s pt.x.mem st res mem last ↔
      res = .returned true (reply d pt.x) ∧ mem = pt.x.mem ∧ last = st := by
  obtain ⟨t,end_,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.result (by simp [Safe,Rule.ready]) h
  have ret : Machine.advance p policy ⟨q,code.ret,t⟩ [] pt.x.mem = .ok (.stop (.returned true t) pt.x.mem) := by
    simp [Machine.advance,code.finish,pure,Except.pure]
  rw [same path]
  unfold Sees At
  simp only [Execution.after ret,Provider.After,visible,← arity code.aligned]
  constructor
  · rintro ⟨_,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨congrArg (Machine.Stop.returned true) (placement end_.known),rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,⟨rfl,rfl,rfl⟩,congrArg (Machine.Stop.returned true) (placement end_.known)⟩

end ViveProofs.Arithmetic.Ambient.Region.Matrix
