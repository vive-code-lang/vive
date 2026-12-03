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
    ∃ text w, Includes text u.render ∧ C.Objects.Parser.worker text = some w ∧
      w.name = member.key.2 ∧
      C.Objects.Machine.build (C.Objects.Declarations.registry u.declarations) (C.Objects.Machine.references u.declarations) w = member.worker := by
  obtain ⟨w,located,built⟩ := Option.map_eq_some'.mp member.parsed
  obtain ⟨row,hit,rfl⟩ := Option.map_eq_some'.mp located
  obtain ⟨member,parsed,named⟩ := (C.Objects.prepare u.definitions).selected hit
  exact ⟨row.1,row.2,(joined (List.mem_append_right _ member) _).after _,parsed,named,built⟩

theorem definition (cert : Certificate p l root u) :
    ∃ text w, Includes text u.render ∧ C.Objects.Parser.worker text = some w ∧
      w.name = l.toModule.symbol root ∧
      C.Objects.Machine.build (C.Objects.Declarations.registry u.declarations) (C.Objects.Machine.references u.declarations) w = cert.link.image.worker := by
  simpa [cert.link.image.key] using memberDefinition cert.link.image.top

/-- Initial value kinds, occupied positions and physical allocation
    extents. All intermediate layouts follow by simulation. -/
structure Initial (c : Certificate p l root u) (base : Bases) (args : Slots) (m : Memory) : Prop where
  typed : FrameOccupancy.Composition.Inputs p.records c.link.original.decl args
  backing : Backed c.link.image.scope base m args

theorem Initial.entry {c : Certificate p l root u} (h : Initial c base args m) :
    Group.Entry c.link.image base m args (arguments args) := by
  have init := c.inputs h.typed
  refine ⟨init,?_⟩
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

/-- At a reached local dereference the designated backing slot
    still contains the bytes present when its pointer was taken. -/
theorem referent (c : Certificate p l root u) (init : Initial c base args m)
    (at_ : C.Objects.Group.state u (l.toModule.symbol root) base fuel (arguments args) m.regions = .go code f stack)
    (step : C.Objects.Group.lookup code f.label = some (.local_ b)) (need : b.needs = some i)
    (ptr : f.slots[i]?.join = some (.loan a)) : f.slots[a.slot]?.join = some (.inline a.captured) := by
  obtain ⟨_,pair,_⟩ := activations c init {} fuel
  rw [at_] at pair
  cases pair with
  | active cur _ =>
    have live := cur.signal
    rw [ObjectC.Group.needs,step] at live
    exact (live _ need _ ptr).2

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
      Match (im.context proc) base last s f.slots := by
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
    (complete : Completed p c.link.original policy args m result final) :
    ∃ fuel ok slots values, result = some (ok,slots) ∧
      execute l root u base args m fuel = .returned ok values final.regions ∧
      outputs c.link.image.proc.decl ok values = represent slots := by
  obtain ⟨fuel,out,ran,seen⟩ := (Optimization.transfer c.link c.link.image.named init.typed).mp complete
  obtain ⟨ok,s,values,rfl,done,live,st⟩ := (execution c init policy fuel).done ran
  exact ⟨fuel,ok,_,values,seen.symm,done,observed live st c.passable⟩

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
    obtain ⟨fuel,_,_,dest,seen,done,same⟩ := source_to_c c init source
    cases seen
    exact ⟨fuel,dest,done,same⟩

end ViveProofs.Renderer.Objects
