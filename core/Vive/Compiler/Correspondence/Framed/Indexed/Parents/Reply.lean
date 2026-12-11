-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Recovery
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Serial

/-! Evaluate a subscript using its actual enclosing value. For a
    captured parent the source and memory can be recovered at the
    earlier production site. An additional field copy operates on
    this resultant cell. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core Reference
open Core.Reference.Machine (Span)
open Frame.Order.Serial (Entry Visit Stack)
variable {σ : Type}

structure ResultAt (σ : Type) where
  finish : Visit σ
  steps : Nat
  cmd : Cells.Command
  raw : Reference.Value
  index : UInt64

structure Lookup (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (x : Cells.Query) (l : Cells.Layout)
    (a : ResultAt σ) : Prop where
  prep : Span p.graph policy a.steps (.next ⟨worker.proc,start.pc,start.slots⟩ ks start.mem)
    (.next ⟨worker.proc,a.finish.pc,a.finish.slots⟩ ks a.finish.mem)
  visit : a.finish.here p policy oracle worker l.pc
  site : Cells.Code x.kind p.graph worker.proc l a.finish.pc a.cmd
  slot : liveAt a.finish.slots l.src = .ok a.raw
  position : readArg a.finish.slots l.index.value = .ok a.index
  source : Enclosing pool p policy oracle worker x l a.finish a.raw
  outcome : Cells.Response a.cmd l p.graph worker.proc policy a.finish.pc a.finish.slots a.finish.mem a.raw a.index

variable {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ} {worker root : Entry σ}
  {v : Visit σ} {x : Cells.Query} {a : ResultAt σ}

theorem Available.lookup (ok : Available pool p worker.proc x l) (types : Typed p.graph policy oracle root)
    (saved : Stack p.graph policy oracle root worker ks)
    (use : Cells.Reading x l p policy oracle worker ks v.pc v.slots v.events v.mem v.host) :
    ∃ a, Lookup pool p policy oracle worker ks v x l a := by
  obtain ⟨pc,now,mem,log,n,c,seen,_,steps,cursor,code,history,old,i,have_,sub,reply⟩ := use
  rw [history.before] at have_
  have indices : seen l.pc = ⟨now,log⟩ := history.stages.current l.ready
  rw [indices] at sub
  exact ⟨⟨⟨pc,now,log,mem,v.host⟩,n,c,old,i⟩,steps,cursor,code,have_,sub,
    ok.enclosing types saved cursor have_,reply⟩

/-- The lookup tests the index at its present visit against the
    array from an earlier evaluation of the original expression. -/
theorem Lookup.snapshot (got : Lookup pool p policy oracle worker ks v x l a) (snapshot : x.snapshot) :
    Earlier pool p policy oracle worker x.owner l.index.first l.src a.finish a.raw ∧
    (∀ item, Cells.Selects a.cmd.method a.finish.mem a.raw a.index.toNat item →
      a.cmd.received l p.graph worker.proc policy a.finish.pc a.finish.slots a.finish.mem item) ∧
    (¬Cells.Found a.cmd.method a.finish.mem a.raw a.index.toNat →
      a.cmd.declined p.graph worker.proc policy a.finish.pc a.finish.slots a.finish.mem) := by
  exact ⟨by simpa [Enclosing,snapshot] using got.source,fun _ hit => got.outcome.read hit,got.outcome.refusal⟩

structure Published (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (field : Fields.Query) (f : Field)
    (run : Operations.Execution σ) (item : Reference.Value) : Prop where
  site : Field.Located field p worker.proc f
  earlier : ∃ raw, Earlier pool p policy oracle worker field.owner f.pc f.copy.src run.visit raw ∧
    liveAt run.visit.slots f.copy.src = .ok raw ∧ f.selects p.graph.records worker.proc field raw item
  result : Evaluated pool p policy oracle worker field.path.rebuild run.visit item
  machine : Operations.Performed p policy oracle worker ks v f.pc f.mark.op run
  width : f.dst < run.visit.slots.size
  out : run.out = ⟨true,run.visit.slots.set! f.dst (some item),run.visit.mem⟩

theorem Accessible.read (site : Accessible pool p worker.proc field) (present : Producer.field field ∈ pool)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker marker) (key : Capture.lookup p.script field.ready = .ok marker) :
    ∃ f run item, Published pool p policy oracle worker ks v field f run item := by
  obtain ⟨f,m,access,plan,from_⟩ := site
  cases Except.ok.inj (key.symm.trans access.location)
  obtain ⟨run,act⟩ := access.read.performed types saved now
  obtain ⟨item,selected,result⟩ := Residents.Copy.read act.source
  obtain ⟨old,raw,was,before,produced,slot⟩ := from_.previous types saved act.here from_.held.forward (Nat.le_refl _)
  have start := plan.interpreted types saved was produced
  have value := access.readValue slot selected
  exact ⟨f,run,item,access,⟨raw,⟨old,_,was,from_.earlier,before,start⟩,slot,value⟩,
    .field present access start before slot value,act,(types.current saved act.here.active).width.symm ▸ access.width,result⟩

theorem Published.member (read : Published pool p policy oracle worker ks v field f run item) :
    liveAt run.out.slots f.dst = .ok item ∧
    Machine.advance p.graph policy ⟨worker.proc,run.visit.pc,run.visit.slots⟩ ks run.visit.mem =
      .ok (.next ⟨worker.proc,run.cmd.yes,run.out.slots⟩ ks run.visit.mem) := by
  refine ⟨by simp [read.out,liveAt,Array.set!_eq_setIfInBounds,read.width],?_⟩
  simpa [Operations.Execution.next,read.out] using read.machine.step

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
