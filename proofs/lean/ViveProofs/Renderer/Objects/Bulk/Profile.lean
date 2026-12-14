-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Reached
import ViveProofs.Renderer.Objects.Bulk.Run

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Reference Native.ObjectC.Machine
open Compiler.Rendered.ObjectProfiles (Workers)
open Compiler.Rendered.ObjectCopies (copies)
open C.Preprocessor (Settings Defines)
open C.Objects.Machine (Bases)

def engine (fast fold : Bool) : C.Objects.Public.Engine :=
  if fast then fun u sym => C.Objects.Bulk.run u sym fold else C.Objects.Group.run

def execute (l : Native.Lowering) (root : String) (cfg : Settings) (defs : Defines) (fold : Bool)
    (u : C.TranslationUnit) (base : Bases) (args : Slots) (m : Memory) (fuel : Nat) :=
  match C.Preprocessor.Projection.source cfg defs u with
  | none => C.Objects.Machine.Status.undefined
  | some unit => engine (C.Preprocessor.Speed.enabled defs) fold unit (l.toModule.symbol root) base fuel (arguments args) m.regions

variable {p : Checked} {l : Native.Lowering} (w : Workers p l root u copies)
variable (cfg : Settings) (defs : Defines) (fold : Bool)

/-- Each configured prefix has the heap and all cells except private
    temporaries of a reached scalar prefix. Every scalar return is realized. -/
theorem prefixes (init : Initial w.baseline base args m) :
    let a := execute l root cfg defs fold u base args m
    let b := Objects.execute l root (w.unit false) base args m
    let arity := w.baseline.link.image.proc.decl.args.length
    ∃ temps, (∀ i ∈ temps, arity ≤ i) ∧ (∀ i, ∃ j, Matched temps (a i) (b j) ∧ Together arity (a i) (b j)) ∧
      (∀ j, ∃ i, Together arity (a i) (b j)) := by
  obtain ⟨hot,parsed,pair,layout⟩ := w.linked
  have ready := safe w.baseline pair layout init
  dsimp only
  rw [w.baseline.link.image.top.layout.2.1]
  refine ⟨pair.cycle.temps,ready.1,?_⟩
  simp only [execute,w.configured cfg defs]
  cases C.Preprocessor.Speed.enabled defs with
  | false =>
    have same (i : Nat) : Matched pair.cycle.temps (Objects.execute l root (w.unit false) base args m i)
        (Objects.execute l root (w.unit false) base args m i) := by
      have valid := Objects.defined w.baseline init i
      cases h : Objects.execute l root (w.unit false) base args m i with
      | undefined => exact (valid h).elim
      | fault => rw [cold w.baseline pair.plain] at h; exact (noFault pair.toPair h).elim
      | running f => cases f; exact .pending (fun _ _ => rfl)
      | returned => exact .returned (fun _ _ => rfl)
    exact ⟨fun i => ⟨i,same i,(same i).visible ready.1⟩,fun i => ⟨i,(same i).visible ready.1⟩⟩
  | true =>
    simp only [engine,↓reduceIte,C.Objects.Bulk.run,parsed,cold w.baseline pair.plain]
    refine ⟨?_,backward pair.toPair fold pair.done ready⟩
    intro i
    rw [initial_eq pair.toPair]
    obtain ⟨j,h⟩ := simulate pair.toPair fold pair.done .same ready i
    exact ⟨j,h,h.visible ready.1⟩

theorem defined (init : Initial w.baseline base args m) (fuel : Nat) :
    execute l root cfg defs fold u base args m fuel ≠ .undefined := by
  obtain ⟨_,_,fwd,_⟩ := prefixes w cfg defs fold init
  obtain ⟨_,_,pair⟩ := fwd fuel
  intro bad
  rw [bad] at pair
  cases pair

theorem faults (init : Initial w.baseline base args m) (policy : RunPolicy) :
    (∃ i vals, execute l root cfg defs fold u base args m i = .fault vals bytes) ↔
      ∃ final, Optimization.Completed p w.baseline.link.original policy args m none final ∧ bytes = final.regions := by
  rw [←Objects.faults w.baseline init policy]
  obtain ⟨_,_,fwd,bwd⟩ := prefixes w cfg defs fold init
  constructor
  · rintro ⟨i,_,done⟩
    obtain ⟨_,_,pair⟩ := fwd i
    rw [done] at pair
    cases pair
  · rintro ⟨j,_,done⟩
    obtain ⟨i,pair⟩ := bwd j
    rw [done] at pair
    generalize execute l root cfg defs fold u base args m i = v at pair
    cases pair

private theorem agrees {q : Proc} (h : Same q.args.length s t) : outputs q ok s = outputs q ok t := by
  apply List.map_congr_left
  intro i hi
  rw [h _ (List.mem_range.mp hi)]

theorem returns (init : Initial w.baseline base args m) (policy : RunPolicy) :
    (∃ fuel slots, execute l root cfg defs fold u base args m fuel = .returned ok slots bytes ∧
      outputs w.baseline.link.image.proc.decl ok slots = values) ↔
    ∃ final slots, Optimization.Completed p w.baseline.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ represent slots = values := by
  rw [←Objects.returns w.baseline init policy]
  obtain ⟨_,_,fwd,bwd⟩ := prefixes w cfg defs fold init
  constructor
  · rintro ⟨i,_,done,seen⟩
    obtain ⟨j,_,pair⟩ := fwd i
    rw [done] at pair
    generalize h : Objects.execute l root (w.unit false) base args m j = status at pair
    cases pair with | returned same => exact ⟨j,_,h,(agrees same).symm.trans seen⟩
  · rintro ⟨j,_,done,seen⟩
    obtain ⟨i,pair⟩ := bwd j
    rw [done] at pair
    generalize h : execute l root cfg defs fold u base args m i = status at pair
    cases pair with | returned same => exact ⟨i,_,h,(agrees same).trans seen⟩

end ViveProofs.Renderer.Objects.Bulk
