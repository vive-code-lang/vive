-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Reached
import ViveProofs.Renderer.Objects.Bulk.Run

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Reference Native.ObjectC.Machine
open Compiler.Rendered.ObjectProfiles (Workers)
open Compiler.Rendered.ObjectCopies (copies)
open C.Preprocessor (Settings Defines)
open C.Objects.Machine (Bases)

def engine (fast : Bool) : C.Objects.Public.Engine :=
  if fast then C.Objects.Bulk.run else C.Objects.Group.run

def execute (l : Native.Lowering) (root : String) (cfg : Settings) (defs : Defines)
    (u : C.TranslationUnit) (base : Bases) (args : Slots) (m : Memory) (fuel : Nat) :=
  match C.Preprocessor.Projection.source cfg defs u with
  | none => C.Objects.Machine.Status.undefined
  | some unit => engine (C.Preprocessor.Speed.enabled defs) unit (l.toModule.symbol root) base fuel (arguments args) m.regions

variable {p : Checked} {l : Native.Lowering} (w : Workers p l root u copies)
variable (cfg : Settings) (defs : Defines)

/-- Every configured prefix matches all slots and bytes of a reached scalar prefix.
    Every scalar return is realized with identical storage. -/
theorem prefixes (init : Initial w.baseline base args m) :
    let a := execute l root cfg defs u base args m
    let b := Objects.execute l root (w.unit false) base args m
    (∀ i, ∃ j, Together sameStorage (a i) (b j)) ∧
      (∀ j, ∃ i, Together (fun _ _ => True) (a i) (b j)) := by
  obtain ⟨hot,parsed,pair,layout⟩ := w.linked
  have ready := safe w.baseline pair layout init
  dsimp only
  simp only [execute,w.configured cfg defs]
  cases C.Preprocessor.Speed.enabled defs with
  | false =>
    have same (rel : C.Objects.Machine.Frame → C.Objects.Machine.Frame → Prop)
        (id_ : ∀ f, rel f f) (i : Nat) : Together rel (Objects.execute l root (w.unit false) base args m i)
        (Objects.execute l root (w.unit false) base args m i) := by
      have valid := Objects.defined w.baseline init i
      cases h : Objects.execute l root (w.unit false) base args m i with
      | undefined => exact (valid h).elim
      | fault => rw [cold w.baseline pair.plain] at h; exact (noFault pair.toPair h).elim
      | running f => exact .pending (id_ f)
      | returned => exact .returned
    exact ⟨fun i => ⟨i,same _ (fun _ => ⟨rfl,rfl⟩) i⟩,fun i => ⟨i,same _ (fun _ => trivial) i⟩⟩
  | true =>
    simp only [engine,↓reduceIte,C.Objects.Bulk.run,parsed,cold w.baseline pair.plain]
    refine ⟨?_,backward pair.toPair ready⟩
    rw [initial_eq pair.toPair]
    exact simulate pair.toPair .same ready

theorem defined (init : Initial w.baseline base args m) (fuel : Nat) :
    execute l root cfg defs u base args m fuel ≠ .undefined := by
  obtain ⟨fwd,_⟩ := prefixes w cfg defs init
  obtain ⟨_,pair⟩ := fwd fuel
  intro bad
  rw [bad] at pair
  cases pair

theorem faults (init : Initial w.baseline base args m) (policy : RunPolicy) :
    (∃ i vals, execute l root cfg defs u base args m i = .fault vals bytes) ↔
      ∃ final, Optimization.Completed p w.baseline.link.original policy args m none final ∧ bytes = final.regions := by
  rw [←Objects.faults w.baseline init policy]
  obtain ⟨fwd,bwd⟩ := prefixes w cfg defs init
  constructor
  · rintro ⟨i,_,done⟩
    obtain ⟨_,pair⟩ := fwd i
    rw [done] at pair
    cases pair
  · rintro ⟨j,_,done⟩
    obtain ⟨i,pair⟩ := bwd j
    rw [done] at pair
    generalize execute l root cfg defs u base args m i = v at pair
    cases pair

theorem returns (init : Initial w.baseline base args m) (policy : RunPolicy) :
    (∃ fuel slots, execute l root cfg defs u base args m fuel = .returned ok slots bytes ∧
      outputs w.baseline.link.image.proc.decl ok slots = values) ↔
    ∃ final slots, Optimization.Completed p w.baseline.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ represent slots = values := by
  rw [←Objects.returns w.baseline init policy]
  obtain ⟨fwd,bwd⟩ := prefixes w cfg defs init
  constructor
  · rintro ⟨i,_,done,seen⟩
    obtain ⟨j,pair⟩ := fwd i
    rw [done] at pair
    generalize h : Objects.execute l root (w.unit false) base args m j = status at pair
    cases pair with | returned => exact ⟨j,_,h,seen⟩
  · rintro ⟨j,_,done,seen⟩
    obtain ⟨i,pair⟩ := bwd j
    rw [done] at pair
    generalize h : execute l root cfg defs u base args m i = status at pair
    cases pair with | returned => exact ⟨i,_,h,seen⟩

end ViveProofs.Renderer.Objects.Bulk
