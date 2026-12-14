-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Incoming.Compiled
import Vive.Compiler.Rendered.ObjectArguments
import Vive.Core.Native.ObjectC.Incoming.Inputs

namespace ViveProofs.Renderer.Objects.Incoming
namespace Public
open Vive Core Reference Native ObjectC.Incoming
open C.Objects.Public (Admitted Arguments)
open C.Objects.Machine (Bases)
open Interleaving (Confined)
open Compiler.Rendered.ObjectInputs (Certificate)
open Compiler.Rendered.ObjectArguments renaming Entry → Envelope
open Optimization (Completed)
variable {p : Checked} {l : Native.Lowering} {u : C.TranslationUnit} {c : Certificate p l root u}
variable {args : Arguments} {base : Bases} {m : Memory} {s : Slots}

abbrev Supplied (c : Certificate p l root u) (args : Arguments) (base : Bases) (m : Memory) (s : Slots) :=
  FrameOccupancy.Composition.Inputs p.records c.link.original.decl s ∧ ObjectC.Incoming.Supplied c.link.image.scope s args base m

abbrev Allowed (e : Envelope c name) (args : Arguments) (base : Bases) :=
  C.Objects.Public.inBounds (ObjectC.inputBounds c.link.original.decl) args ∧ Admitted e.header.parameters args base

abbrev call (_e : Envelope c name) (args : Arguments) (base : Bases) (m : Memory) (fuel : Nat) (h : C.Views.Helpers) :=
  C.Objects.Incoming.exportCall u name args base m.regions fuel h

theorem preflight (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) :
    C.Objects.Public.preflight e.header args base h ↔ Allowed e args base := e.guards.admits helpers

/-- A public caller supplies typed values in live storage. After the
    pointer checks, the worker can protect every byte outside the
    union of declared mutable ranges, including all slice contents. -/
theorem entered (e : Envelope c name) (supplied : Supplied c args base m s) (ok : Allowed e args base) :
    Initial c (protected_ e.header args) base s (C.Objects.Public.worker args) m := by
  obtain ⟨store,ready⟩ := supplied.2.enter e.valid supplied.1.arity ok.2
  refine ⟨supplied.1,?_,ready⟩
  rwa [(c.inputs supplied.1).arity,c.link.image.entry.2.1] at store

theorem refused (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) (invalid : ¬Allowed e args base) :
    call e args base m fuel h = .returned false m.regions := by
  have h' := mt (preflight e helpers).mp invalid
  simp [call,C.Objects.Incoming.exportCall,C.Objects.Public.run,show C.Objects.Public.wrapper u name = _ from e.parsed,C.Objects.Public.invoke,h']

theorem invoke (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) (admit : Allowed e args base) :
    call e args base m fuel h = C.Objects.Public.release e.header args base
      (Incoming.run c base (C.Objects.Public.worker args) m fuel) := by
  have passed := (preflight e helpers).mpr admit
  simp [call,C.Objects.Incoming.exportCall,C.Objects.Public.run,show C.Objects.Public.wrapper u name = _ from e.parsed,C.Objects.Public.invoke,passed,e.invokes,Incoming.run]

theorem release (e : Envelope c name) (flag : Bool) :
    C.Objects.Public.release e.header args base (.returned flag vals bytes) = .returned flag bytes := by
  cases flag
  · exact C.Objects.Public.refused
  · exact C.Objects.Public.released (by rw [e.valid.2.1]; rfl)

theorem defined (e : Envelope c name) (helpers : C.Views.Helpers.Linked h)
    (supplied : Allowed e args base → Supplied c args base m s) (fuel : Nat) : call e args base m fuel h ≠ .undefined := by
  by_cases ok : Allowed e args base
  · rw [invoke e helpers ok]
    have ⟨a,b⟩ := Incoming.defined c (entered e (supplied ok) ok) fuel
    cases got : Incoming.run c base (C.Objects.Public.worker args) m fuel with
    | undefined => exact (a got).elim
    | fault => exact (b _ _ got).elim
    | running => intro e; cases e
    | returned => rw [release]; intro e; cases e
  rw [refused e helpers ok]
  intro e; cases e

theorem produced (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) (supplied : Supplied c args base m s)
    (ok : Allowed e args base) (ran : call e args base m fuel h = .returned flag bytes) :
    ∃ vals, Incoming.run c base (C.Objects.Public.worker args) m fuel = .returned flag vals bytes := by
  rw [invoke e helpers ok] at ran
  have no := (Incoming.defined c (entered e supplied ok) fuel).2
  cases hit : Incoming.run c base (C.Objects.Public.worker args) m fuel <;> rw [hit] at ran
  case returned => rw [release] at ran; cases ran; exact ⟨_,rfl⟩
  case fault => exact (no _ _ hit).elim
  all_goals cases ran

/-- Trace a public return to the original selected program. Both
    successful and refused worker calls have their exact source byte
    effects. Every byte outside a declared writable span is framed. -/
theorem completed (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) (supplied : Supplied c args base m s)
    (ok : Allowed e args base) (ran : call e args base m fuel h = .returned flag bytes) :
    ∃ fields final, Completed p c.link.original policy s m (some (flag,fields)) final ∧ bytes = final.regions ∧
      Confined (physical (C.Objects.Incoming.writes e.header.parameters args)) m final := by
  obtain ⟨_,result⟩ := produced e helpers supplied ok ran
  obtain ⟨fields,final,done,heap,_,edit⟩ := c_to_source c (entered e supplied ok) policy result
  exact ⟨fields,final,done,heap,edit.weaken (fun _ _ hit => Classical.byContradiction hit)⟩

theorem returns (e : Envelope c name) (helpers : C.Views.Helpers.Linked h) (supplied : Allowed e args base → Supplied c args base m s) :
    (∃ fuel, call e args base m fuel h = .returned flag bytes) ↔
      (¬Allowed e args base ∧ flag = false ∧ bytes = m.regions) ∨
      (Allowed e args base ∧ ∃ fields final, Completed p c.link.original policy s m (some (flag,fields)) final ∧ bytes = final.regions) := by
  constructor
  · rintro ⟨fuel,run_⟩
    by_cases ok : Allowed e args base
    · obtain ⟨fields,final,source,heap,_⟩ := completed (policy := policy) e helpers (supplied ok) ok run_
      exact .inr ⟨ok,fields,final,source,heap⟩
    rw [refused e helpers ok] at run_
    cases run_
    exact .inl ⟨ok,rfl,rfl⟩
  · rintro (⟨bad,rfl,rfl⟩ | ⟨ok,_,_,done,rfl⟩)
    · exact ⟨0,refused e helpers bad⟩
    obtain ⟨fuel,_,ret,_⟩ := source_to_c c (entered e (supplied ok) ok) done
    exact ⟨fuel,by rw [invoke e helpers ok,ret,release]⟩

end Public

end ViveProofs.Renderer.Objects.Incoming
