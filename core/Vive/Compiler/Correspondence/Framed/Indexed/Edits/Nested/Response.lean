-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Apply
import Vive.Compiler.Correspondence.Framed.Indexed.Stages

/-! The values driving the selected edit are the earlier subscript
    snapshots in source order and the post-RHS storage and item. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference
open Frame.Order.Serial (Visit Entry Stack)
open Region.Reference (Span)

structure Edit (σ : Type) where
  visit : Visit σ
  points : Nat → Frame.Order.Visit
  input : Workers.Input
  result : Value

structure Performed (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (assign : Assignment)
    (plan : Plan) (run : Edit σ) : Prop where
  order : start.events <+: run.visit.events
  host : run.visit.host = start.host
  prefix_ : ∃ n, Span p.graph policy n (.next ⟨worker.proc,start.pc,start.slots⟩ ks start.mem)
    (.next ⟨worker.proc,run.visit.pc,run.visit.slots⟩ ks run.visit.mem)
  here : run.visit.here p policy oracle worker assign.rhs.ready
  operands : Staged assign p worker.proc policy (entrySlots worker.proc worker.args) run.visit.slots run.visit.events run.points
  ready : Initial plan p.graph policy run.visit.slots run.visit.mem run.input
  changed : Applied p worker.proc plan run.input run.visit.pc ks run.result

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {root worker : Entry σ} {v : Visit σ} {a : Assignment} {plan : Plan}

theorem CheckedPlan.run (check : CheckedPlan w p worker.proc a plan) (args : Prepared w p worker.proc a)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker a.rhs.ready) :
    ∃ run, Performed p policy oracle worker ks v a plan run := by
  obtain ⟨pc,s,m,events,k,ready,order,pre,here⟩ := (check.2 _ now.reached).reaches types saved now
  have seen := types.current saved here.active
  obtain ⟨points,trace⟩ := args.staged (here.active.actual.size.symm.trans seen.width) here.lexical
  have homes := Frame.Homes.knowledge (here.active.actual.size.symm.trans seen.width) here.active.actual.visit
  obtain ⟨x,out,held,ran⟩ := ready.run (ks:=ks) (policy:=policy) check.1 seen homes
  exact ⟨⟨⟨pc,s,events,m,v.host⟩,points,x,out⟩,order,rfl,⟨k,pre⟩,here,trace,held,ran⟩

variable {run : Edit σ}

theorem Performed.coordinate (read : Performed p policy oracle worker ks v a plan run)
    (declared : Declared w p worker.proc a plan) (mem : j ∈ a.indices) :
    j.at_ run.points = .ok (run.input.numbers.value j.value.saved) := by
  rw [←read.operands.saved mem]
  exact read.ready.coords _ (declared.indices.symm ▸ List.mem_map_of_mem mem)

theorem Performed.supplied (read : Performed p policy oracle worker ks v a plan run) :
    liveAt (run.points a.rhs.ready).slots plan.root = .ok run.input.storage ∧
    liveAt (run.points a.rhs.ready).slots plan.item = .ok run.input.item := by
  rw [read.operands.replacement]
  exact ⟨read.ready.root,read.ready.item⟩

theorem Performed.travel (read : Performed p policy oracle worker ks v a plan run) :
    ∃ n, Span p.graph policy n (.next ⟨worker.proc,v.pc,v.slots⟩ ks v.mem)
      (.next ⟨worker.proc,run.result.pc,run.result.slots⟩ ks run.visit.mem) := by
  obtain ⟨_,pre⟩ := read.prefix_
  obtain ⟨_,rest⟩ := read.changed.path
  rw [read.ready.policy,read.ready.slots,read.ready.mem] at rest
  exact ⟨_,pre.append rest⟩

theorem Performed.exact (read : Performed p policy oracle worker ks v a plan run)
    (fit : plan.buffered = true → run.input.cells.size < UInt64.size) :
    Workers.Resulting run.input.storage run.input.item (plan.ordinals run.input) run.result.ok run.result.next run.result.old :=
  read.changed.reply.exact fun h => ⟨plan.holder read.ready.shape h,fit h⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
