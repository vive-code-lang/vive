-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Samples
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Parent
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Run

/-! At the terminal copy of a resident path, the machine publishes
    precisely the member selected in its original receiver. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open Frame.Order.Serial (Entry Visit Stack)

variable {σ : Type} {p : Frame.Order.Program} {worker root : Entry σ} {v : Visit σ} {s : Slots}
  {policy : RunPolicy} {oracle : Provider.Oracle σ} {x : Query} {r : Request} {it : Reference.Value}
  {sel : Selection σ} {run : Operations.Execution σ}

theorem Copy.read {cp : Copy} (ran : runOp policy s m (cp.op dst) = .ok out) :
    ∃ item, readPlace s cp.src cp.path = .ok item ∧ out = ⟨true,s.set! dst (some item),m⟩ := by
  cases load : readPlace s cp.src cp.path <;> simp [Copy.op,runOp,Reference.scalarResult,load,bind,Except.bind,pure,Except.pure] at ran
  exact ⟨_,rfl,ran.symm⟩

structure Lookup (x : Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (r : Request) (sel : Selection σ)
    (it : Reference.Value) (run : Operations.Execution σ) : Prop where
  origin : Parent x p policy oracle worker sel.first.visit (material sel.raw)
  selected : Resolved p policy oracle worker sel r.ty r.src r.first r.rest r.leaf it run.visit
  copy : Operations.Performed p policy oracle worker ks v r.stop (r.copy.op r.dst) run
  bound : r.dst < run.visit.slots.size
  result : run.out = ⟨true,run.visit.slots.set! r.dst (some it),run.visit.mem⟩

theorem Located.loaded (loc : Located x p worker.proc r)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker r.stop) :
    ∃ sel it run, Lookup x p policy oracle worker ks v r sel it run := by
  obtain ⟨run,copy⟩ := loc.use.performed typed saved now
  have cur := typed.current saved copy.here.active
  have width : Width worker := copy.here.active.actual.size.symm.trans cur.width
  obtain ⟨item,get,done⟩ := Copy.read copy.source
  obtain ⟨sel,path⟩ := loc.route.read width copy.here get
  exact ⟨sel,item,run,loc.receiver.parent width path.here path.parent,path,copy,cur.width.symm ▸ loc.width,done⟩

theorem Lookup.authored (proof : Located x p worker.proc r) (h : Lookup x p policy oracle worker ks v r sel it run) :
    sel.samples.map (·.input.expr) = x.path.coordinates ∧ sel.samples.map (·.input.fields) = x.path.selectors ∧
      ∀ u ∈ sel.samples, u.input.coordinate.Known p.script u.input.value := by
  apply proof.toOrdered.authored
  simp [Selection.samples,Subscripts.indices,h.selected.head,h.selected.tail_]

theorem Lookup.value_iff (h : Lookup x p policy oracle worker ks v r sel it run) :
    Selects p.graph.records worker.proc.decl.layoutSite r.ty (material sel.raw) sel.keys r.leaf item ↔ item = it :=
  ⟨fun found => (found.unique h.selected.value).2,fun eq => eq.symm ▸ h.selected.value⟩

theorem Lookup.published (h : Lookup x p policy oracle worker ks v r sel it run) :
    let slots := run.visit.slots.set! r.dst (some it)
    liveAt slots r.dst = .ok it ∧ Machine.advance p.graph policy ⟨worker.proc,run.visit.pc,run.visit.slots⟩ ks run.visit.mem =
      .ok (.next ⟨worker.proc,run.cmd.yes,slots⟩ ks run.visit.mem) := by
  refine ⟨by simp [liveAt,Array.set!_eq_setIfInBounds,h.bound],?_⟩
  simpa [Operations.Execution.next,h.result] using h.copy.step

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
