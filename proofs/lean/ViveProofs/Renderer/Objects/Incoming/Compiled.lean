-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Incoming.Run
import Vive.Compiler.Rendered.ObjectInputs
import ViveProofs.Renderer.Optimization

namespace ViveProofs.Renderer.Objects.Incoming
open Vive Core Reference Native ObjectC.Incoming
open C.Objects.Machine (Status Bases)
open ObjectC.Machine (InitialCells Cells Holds)
open FrameOccupancy.Composition (Inputs)
open Interleaving (Addresses Confined)
open Compiler.Rendered.ObjectInputs (Certificate)
open Optimization (Completed)
variable {p : Checked} {l : Native.Lowering} {u : C.TranslationUnit}

structure Initial (c : Certificate p l root u) (protected_ : Addresses) (base : Bases) (args : Slots) (raw : Cells) (m : Memory) : Prop where
  typed : Inputs p.records c.link.original.decl args
  store : InitialCells c.link.image.worker.worker.params.length c.link.image.scope base m args raw
  ready : Ready c.link.image.scope protected_ base m args raw

theorem Initial.entry (h : Initial c f base args raw m) : Entry c.link.image f base m args raw :=
  ⟨c.inputs h.typed,h.store,h.ready⟩

abbrev run (_c : Certificate p l root u) (base : Bases) (raw : Cells) (m : Memory) (fuel : Nat) :=
  C.Objects.Incoming.run u (l.toModule.symbol root) base fuel raw m.regions

theorem execution (c : Certificate p l root u) (init : Initial c f base args raw m) (policy : RunPolicy) (fuel : Nat) :
    Outcome c.link.image policy f base m
      (fun k => Machine.exec c.link.target.graph policy (fuel+k) (Machine.frame c.link.image.proc args) [] m)
      (run c base raw m fuel) := execute c.link.target.checked.typed init.entry fuel

theorem defined (c : Certificate p l root u) (init : Initial c f base args raw m) (fuel : Nat) :
    run c base raw m fuel ≠ .undefined ∧ ∀ vals heap,run c base raw m fuel ≠ .fault vals heap := by
  have h := execution c init {} fuel
  constructor
  · intro e; rw [e] at h; exact h
  · intro _ _ e; rw [e] at h; exact h

/-- At any finite prefix every incoming slice and live element
    pointer represents its complete source value in the current
    heap. Every protected byte still has its entry value. -/
theorem prefix_ (c : Certificate p l root u) (init : Initial c f base args raw m) (policy : RunPolicy)
    (ran : run c base raw m fuel = .running t) :
    let im := c.link.image
    ∃ pos vals last, Workers.Prefix c.link.target.graph policy fuel (.next (Machine.frame im.proc args) [] m)
      (.next ⟨im.proc,pos,vals⟩ [] last) ∧ t.label = C.label pos ∧ t.heap = last.regions ∧
      Frame im c.link.target.notes policy f base (entrySlots im.proc args) pos vals t.slots last ∧
      Confined (other f) m last := location c.link.target.checked.typed init.entry ran

def Reports (im : Image p root symbol u) (f : Addresses) (base : Bases) (m : Memory)
    (fields : List (Option Value)) (vals : Cells) :=
  fields.length = im.proc.decl.args.length ∧ ∀ i x, fields[i]? = some (some x) → ∃ d, vals[i]? = some (some d) ∧
    Holds im.scope.alignments base m (im.scope.kind i) x d ∧ Access f base m x (some d) (im.scope.kind i)

private theorem reports (im : Image p root sym u) (st : State im.scope f base m s vals) :
    Reports im f base m ((List.range im.proc.decl.args.length).map fun i => s[i]!) vals := by
  refine ⟨by simp,?_⟩
  intro i x hit
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  simp only [List.length_map,List.length_range] at bound
  have present : s[i]? = some (some x) := Option.join_eq_some.mp (by simpa [bound,CallInventory.value_eq_join] using hit)
  have vars : i < im.scope.vars.length := by
    change i < (im.worker.worker.params ++ im.worker.worker.locals).length
    rw [List.length_append,←im.entry.2.1]
    omega
  obtain ⟨d,pos,stored⟩ := st.store.has vars present
  exact ⟨d,pos,stored,by simpa [pos] using st.ready present⟩

private theorem Outcome.done {result : Nat → Result (Machine.Stop × Memory)} {im : Image p root sym u} (ok : Outcome im policy f base m result tgt)
    (ran : result 0 = .ok (.returned flag s,last)) :
    ∃ vals, tgt = .returned flag vals last.regions ∧ State im.scope f base last s vals ∧ Confined (other f) m last := by
  cases tgt with
  | undefined | fault => contradiction
  | running frame => obtain ⟨_,_,_,_,_,_,_,more⟩ := ok; rw [more 0] at ran; cases ran
  | returned status vals heap =>
    obtain ⟨s',m',more,rfl,st,kept,_⟩ := ok
    cases (more 0).symm.trans ran
    exact ⟨vals,rfl,st,kept⟩

theorem source_to_c (c : Certificate p l root u) (init : Initial c f base args raw m)
    (complete : Completed p c.link.original policy args m (some (ok,slots)) final) :
    ∃ fuel values, run c base raw m fuel = .returned ok values final.regions ∧
      Reports c.link.image f base final slots values ∧ Confined (other f) m final := by
  obtain ⟨fuel,out,ran,seen⟩ := (Optimization.transfer c.link c.link.image.named init.typed).mp complete
  cases out with
  | fault => cases seen
  | returned flag frame =>
    obtain ⟨values,done,st,kept⟩ := (execution c init policy fuel).done ran
    cases seen
    exact ⟨fuel,values,done,reports _ st,kept⟩

theorem c_to_source (c : Certificate p l root u) (init : Initial c f base args raw m) (policy : RunPolicy)
    (complete : run c base raw m fuel = .returned ok values bytes) :
    ∃ slots final, Completed p c.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ Reports c.link.image f base final slots values ∧ Confined (other f) m final := by
  have agree := execution c init policy fuel
  rw [complete] at agree
  obtain ⟨s,last,more,heap,st,kept,_⟩ := agree
  exact ⟨_,last,(Optimization.transfer c.link c.link.image.named init.typed).mpr ⟨fuel,_,more 0,rfl⟩,heap,reports _ st,kept⟩

theorem returns (c : Certificate p l root u) (init : Initial c f base args raw m) (policy : RunPolicy) :
    (∃ fuel vals, run c base raw m fuel = .returned ok vals bytes) ↔
      ∃ slots final, Completed p c.link.original policy args m (some (ok,slots)) final ∧ bytes = final.regions := by
  constructor
  · rintro ⟨_,_,done⟩
    obtain ⟨slots,final,source,heap,_⟩ := c_to_source c init policy done
    exact ⟨slots,final,source,heap⟩
  · rintro ⟨_,_,done,rfl⟩
    obtain ⟨fuel,vals,ret,_⟩ := source_to_c c init done
    exact ⟨fuel,vals,ret⟩

end ViveProofs.Renderer.Objects.Incoming
