-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Primitive
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Direct
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Run
import Vive.Compiler.Correspondence.Framed.Indexed.Stages

/-! At a direct exchange the index is the value read before
    evaluating the replacement. Storage and replacement are the
    two inputs present after that evaluation and frame preparation. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits
open Core Reference
open Frame.Order.Serial (Visit Entry Stack)
open Residents (material)

structure Change (σ : Type) where
  run : Operations.Execution σ
  points : Nat → Frame.Order.Visit
  carrier : Reference.Value
  index : UInt64

def Change.cell? (c : Change σ) := select (material c.carrier) [c.index.toNat]

structure Updated (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (a : Assignment) (d : Dest) (c : Change σ) : Prop where
  run : Operations.Performed p policy oracle worker ks v a.rhs.ready (d.op a) c.run
  operands : Staged a p worker.proc policy (entrySlots worker.proc worker.args) c.run.visit.slots c.run.visit.events c.points
  input : liveAt c.run.visit.slots d.root = .ok c.carrier
  subscript : d.index.at_ c.points = .ok c.index
  root : d.root < c.run.visit.slots.size
  item : a.item < c.run.visit.slots.size
  distinct : d.root ≠ a.item
  result : ResultOf (material c.carrier) [c.index.toNat] d.root a.item c.run.visit.slots c.run.visit.mem c.run.out

variable {σ : Type} {p : Frame.Order.Program} {worker root : Entry σ} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {v : Visit σ} {a : Assignment} {c : Change σ} {d : Dest}

theorem Direct.run (place : Direct w p worker.proc a d) (args : Prepared w p worker.proc a)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker a.rhs.ready) :
    ∃ c, Updated p policy oracle worker ks v a d c := by
  obtain ⟨run,op⟩ := place.read.performed types saved now
  have width := (types.current saved op.here.active).width
  obtain ⟨seen,timeline⟩ := args.staged (op.here.active.actual.size.symm.trans width) op.here.lexical
  obtain ⟨carrier,i,storage,pos,effect⟩ := exchange op.source
  have prev := timeline.saved (x:=d.index) (by simp [place.indices])
  exact ⟨⟨run,seen,carrier,i⟩,op,timeline,storage,prev.symm.trans pos,width.symm ▸ place.root,width.symm ▸ place.item,place.separate,effect⟩

theorem Updated.accepted (h : Updated p policy oracle worker ks v a d c) : c.run.out.ok = c.cell?.isSome :=
  h.result.accepted

theorem Updated.refusal (h : Updated p policy oracle worker ks v a d c) (miss : c.cell? = none) :
    let old := c.run.visit
    Machine.advance p.graph policy ⟨worker.proc,old.pc,old.slots⟩ ks old.mem = .ok (.next ⟨worker.proc,c.run.cmd.no,old.slots⟩ ks old.mem) := by
  simpa [Operations.Execution.next,h.result.refusal miss] using h.run.step

theorem Updated.published (h : Updated p policy oracle worker ks v a d c) (valid : c.cell? = some old) :
    ∃ holder item, liveAt (c.points a.rhs.ready).slots a.item = .ok item ∧
      replace (material c.carrier) item [c.index.toNat] = some (holder,old) ∧
      liveAt c.run.out.slots d.root = .ok holder ∧ liveAt c.run.out.slots a.item = .ok old ∧
      Machine.advance p.graph policy ⟨worker.proc,c.run.visit.pc,c.run.visit.slots⟩ ks c.run.visit.mem =
        .ok (.next ⟨worker.proc,c.run.cmd.yes,c.run.out.slots⟩ ks c.run.visit.mem) := by
  obtain ⟨next,item,have_,set_,dst,src,ok,mem⟩ := h.result.changed valid h.root h.item h.distinct
  rw [h.operands.replacement]
  exact ⟨next,item,have_,set_,dst,src,by simpa [Operations.Execution.next,ok,mem] using h.run.step⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits
