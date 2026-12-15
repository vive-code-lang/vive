-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Outputs
import ViveProofs.Renderer.Objects.Group.Execution
import Vive.Compiler.Rendered.ObjectWorkers
import ViveProofs.Renderer.Optimization
import ViveProofs.Diagnostics.Debug.Definition

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Bases)
open Compiler.Rendered.ObjectWorkers (Certificate)
open Optimization (Completed Observation)
open Diagnostics.Debug.Definition (Includes joined)
variable {result : Observation} {l : Native.Lowering} {u : C.TranslationUnit}

theorem memberDefinition (member : ObjectC.Group.Member p u) :
    ∃ text w, Includes text u.render ∧ C.Objects.Parser.typedWorker text = some (member.worker.signed,w) ∧
      w.name = member.key.2 ∧
      C.Objects.Machine.build (C.Objects.Machine.support u.declarations) member.worker.signed w = member.worker := by
  obtain ⟨text,mem,read,name,eq⟩ := C.Objects.Machine.definition member.parsed
  exact ⟨text,member.worker.worker,(joined (List.mem_append_right _ mem) _).after _,read,name,eq⟩

theorem definition (cert : Certificate p l root u) :
    ∃ text w, Includes text u.render ∧ C.Objects.Parser.typedWorker text = some (cert.link.image.worker.signed,w) ∧
      w.name = l.toModule.symbol root ∧
      C.Objects.Machine.build (C.Objects.Machine.support u.declarations) cert.link.image.worker.signed w = cert.link.image.worker := by
  simpa [cert.link.image.key] using memberDefinition cert.link.image.top

/-- Initial value kinds, occupied positions and physical allocation
    extents. All intermediate layouts follow by simulation. -/
structure Initial (c : Certificate p l root u) (base : Bases) (args : Slots) (m : Memory) : Prop where
  typed : FrameOccupancy.Composition.Inputs p.records c.link.original.decl args
  backing : Backed c.link.image.scope base m args

theorem Initial.entry {c : Certificate p l root u} (h : Initial c base args m) :
    Group.Entry c.link.image base m args (arguments args) := by
  have init := c.inputs h.typed
  refine ⟨init,?_,ObjectC.Locals.initial⟩
  rw [←c.link.image.top.layout.2.1,←init.arity]
  apply Backed.store h.backing
  rw [init.arity]; exact c.passable

abbrev execute (l : Native.Lowering) (root : String) (u : C.TranslationUnit) (base : Bases)
    (args : Slots) (m : Memory) (fuel : Nat) :=
  C.Objects.Group.run u (l.toModule.symbol root) base fuel (arguments args) m.regions

/-- The physical activation stack and reference continuations
    describe the same invocations, including every saved caller. -/
theorem activations (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy) (fuel : Nat) :
    ∃ t, Group.Snapshot c.link.image c.link.target.notes policy base (Group.first c.link.image args m) fuel t
      (C.Objects.Group.state u (l.toModule.symbol root) base fuel (arguments args) m.regions) :=
  Group.state c.link.image c.link.target.checked.typed init.entry fuel

/-- Each physical local pointer, at any prefix, still denotes the
    original value in its owner slot. The owning activation can be
    the current one or any of its suspended callers. -/
theorem referent {i : Nat} (c : Certificate p l root u) (init : Initial c base args m)
    (stable : c.link.image.allPointers)
    (at_ : C.Objects.Group.state u (l.toModule.symbol root) base fuel (arguments args) m.regions = .go code f stack)
    (ptr : f.slots[i]?.join = some (.loan a)) :
    C.Objects.Machine.slot f.slots (stack.map C.Objects.Group.Saved.slots) a.depth a.slot = some a.backing.datum := by
  obtain ⟨_,pair,_⟩ := activations c init {} fuel
  rw [at_] at pair
  cases pair with
  | active cur _ =>
    have full := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp stable _ cur.member)
    exact cur.referent (by simp [ObjectC.Group.needs,full]) ptr

/-- Each fuel-limited prefix of the emitted worker reaches the exact
    reference continuation in the validated optimized graph. -/
theorem execution (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy) (fuel : Nat) :
    Group.Agreement c.link.image c.link.target.notes policy base (Group.first c.link.image args m) fuel
      (execute l root u base args m fuel) :=
  Group.worker c.link.image c.link.target.checked.typed init.entry fuel

/-- The matching reference prefix consists of exactly `fuel`
    successful advance steps from the optimized procedure's entry. -/
theorem location (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy)
    (ran : execute l root u base args m fuel = .running f) :
    let im := c.link.image
    let graph := c.link.target.graph
    ∃ proc ∈ im.all, ∃ pc s stack last, Workers.Prefix graph policy fuel (Group.first im args m)
      (.next ⟨proc.proc,pc,s⟩ stack last) ∧ f.label = C.label pc ∧ f.heap = last.regions ∧
      Match (im.context proc) base last s f.slots ∧
      ObjectC.Partition.Tracked (im.context proc) base last (ObjectC.Partition.phase proc.aliases pc) s f.slots := by
  have run := execution c init policy fuel
  rw [ran] at run
  exact run.location

theorem defined (c : Certificate p l root u) (init : Initial c base args m) (fuel : Nat) :
    execute l root u base args m fuel ≠ .undefined :=
  (execution c init {} fuel).defined

/-- A complete source execution supplies a C return with its exact
    status, observable values and region contents. This includes writes
    performed on the path to a refusal. -/
theorem source_to_c (c : Certificate p l root u) (init : Initial c base args m)
    (complete : Completed p c.link.original policy args m (some (ok,slots)) final) :
    ∃ fuel values, execute l root u base args m fuel = .returned ok values final.regions ∧
      outputs c.link.image.proc.decl ok values = represent slots := by
  obtain ⟨fuel,out,ran,seen⟩ := (Optimization.transfer c.link c.link.image.named init.typed).mp complete
  cases out with
  | fault => cases seen
  | returned flag frame =>
    obtain ⟨values,done,live,st⟩ := (execution c init policy fuel).done ran
    cases seen
    exact ⟨fuel,values,done,observed live st c.passable⟩

theorem sourceFault (c : Certificate p l root u) (init : Initial c base args m)
    (complete : Completed p c.link.original policy args m none final) :
    c.link.image.worker.signed ∧ ∃ fuel values, execute l root u base args m fuel = .fault values final.regions := by
  obtain ⟨fuel,out,ran,seen⟩ := (Optimization.transfer c.link c.link.image.named init.typed).mp complete
  cases out with
  | returned => cases seen
  | fault =>
    obtain ⟨signed,vals,done⟩ := (execution c init policy fuel).aborted ran
    exact ⟨signed,fuel,vals,done⟩

theorem targetFault (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy)
    (complete : execute l root u base args m fuel = .fault values bytes) :
    c.link.image.worker.signed ∧ ∃ final, Completed p c.link.original policy args m none final ∧ bytes = final.regions := by
  have agree := execution c init policy fuel
  rw [complete] at agree
  obtain ⟨signed,_,final,done,heap⟩ := agree.faulted
  exact ⟨signed,final,(Optimization.transfer c.link c.link.image.named init.typed).mpr ⟨fuel,_,done,rfl⟩,heap⟩

theorem faults (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy) :
    (∃ fuel vals, execute l root u base args m fuel = .fault vals bytes) ↔
      ∃ final, Completed p c.link.original policy args m none final ∧ bytes = final.regions := by
  constructor
  · rintro ⟨_,_,done⟩
    exact (targetFault c init policy done).2
  · rintro ⟨_,done,rfl⟩
    exact (sourceFault c init done).2

/-- Every C return, including refusal, is realized by the original
    source graph from its entry. -/
theorem c_to_source (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy)
    (complete : execute l root u base args m fuel = .returned ok values bytes) :
    ∃ slots final, Completed p c.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ outputs c.link.image.proc.decl ok values = represent slots := by
  have agree := execution c init policy fuel
  rw [complete] at agree
  obtain ⟨s,final,done,heap,live,st⟩ := agree.returned
  exact ⟨_,final,(Optimization.transfer c.link c.link.image.named init.typed).mpr ⟨fuel,_,done,rfl⟩,heap,observed live st c.passable⟩

/-- The two machines have precisely the same observable final byte
    tables and public tuples at each return status. -/
theorem returns (c : Certificate p l root u) (init : Initial c base args m) (policy : RunPolicy) :
    (∃ fuel slots, execute l root u base args m fuel = .returned ok slots bytes ∧
      outputs c.link.image.proc.decl ok slots = values) ↔
    ∃ final slots, Completed p c.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ represent slots = values := by
  constructor
  · rintro ⟨_,_,ran,rfl⟩
    obtain ⟨slots,final,source,heap,same⟩ := c_to_source c init policy ran
    exact ⟨final,slots,source,heap,same.symm⟩
  · rintro ⟨_,_,source,rfl,rfl⟩
    obtain ⟨fuel,dest,done,same⟩ := source_to_c c init source
    exact ⟨fuel,dest,done,same⟩

end ViveProofs.Renderer.Objects
