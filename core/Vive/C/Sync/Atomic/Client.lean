-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Frame
import Vive.C.Sync.Atomic.Events

/-! Select an actual std/sync AtomicWord body and its raw call. A defined execution of the supplied C provider determines the precise status, output slots, native operation trace and logical registry of the checked source wrapper. The source execution exists for every admitted call and every sufficiently large instruction budget. -/
namespace Vive.C.Sync.Atomic

open Core.Reference.Library
namespace Public
open Probe (Sym Cells env)

def reader (p : Core.Checked) : Adapter.Reader env p where
  primitive := Adapter.structured? Probe.state

abbrev Plan (op : Op) (p : Core.Checked) (q : Core.CheckedProc) :=
  Transfer.Exchange env p q op.symbol (Probe.initial op) (Probe.params (Probe.num 0) .vacant op)
    (Probe.reply op) (result op) (Probe.final_ op)

def name (op : Op) := "atomic_" ++ op.suffix
def select (op : Op) (p : Core.Checked) (q : Core.CheckedProc) : Option (Plan op p q) :=
  Transfer.exchange? (reader p) q op.symbol (Probe.initial op) (Probe.params (Probe.num 0) .vacant op)
    (Probe.reply op) (result op) (Probe.final_ op)

def resolve (p : Core.Checked) (q : Core.CheckedProc) : Option ((op : Op) × Plan op p q) := do
  let op ← all.find? (name · == q.decl.sourceName)
  return ⟨op,←select op p q⟩

variable {q : Request} {alloc : Allocator} {state : State} {out : Outcome}
variable (compiled : Plan q.op p proc) (c : Checked text) (given : q.allocation (alloc state))

def Replays (p : Core.Checked) (proc : Core.CheckedProc) (policy : Core.RunPolicy) (q : Request) (source : String)
    (alloc : Allocator) (state : State) (mem : Core.Reference.Memory) (out : Outcome) :=
  Transfer.Replays (driver source alloc) p policy proc (args q) mem state out.reply.ok (final_ out.reply q) (state.next out)

include compiled c given in
theorem replay (ran : Atomic.run text state.heap q = some out) : Replays p proc policy q text alloc state mem out := by
  let x := Probe.Sample.mk q (out.reply.output.getD 0) policy mem
  obtain ⟨writes_,status⟩ := initializes c ran
  obtain ⟨slots,public_⟩ := Probe.answered (policy := policy) (m := mem) q writes_
  have raw := supplied (mem := mem) compiled.visit.call.native given ran
  have posted : Transfer.Replied (driver text alloc).oracle q.op.symbol ((env x).slots (Probe.params (Probe.num 0) .vacant q.op))
      ((env x).memory 0) state ⟨out.reply.ok,(env x).slots (Probe.reply q.op out.reply.ok),(env x).memory 0⟩ (state.next out) := by
    rw [Probe.issued,slots]
    exact raw
  have done_ := (compiled.unique (x := x) posted).replays coherent
  rw [Probe.entry,public_,←status] at done_
  exact done_

include compiled c given in
theorem correct (live : Live state.heap) (ready : Ready state.heap q) (policy : Core.RunPolicy) (mem : Core.Reference.Memory) :
    ∃ out, Atomic.run text state.heap q = some out ∧
      Replays p proc policy q text alloc state mem out ∧
      spec state.project q = some ((state.next out).project,out.reply) ∧ Live (state.next out).heap := by
  obtain ⟨out,run_⟩ := c.total ready
  have same := c.refines live ready
  rw [run_] at same
  exact ⟨out,run_,replay compiled c given run_,same.symm,c.live live ready run_⟩

end Public

end Vive.C.Sync.Atomic
