-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Compiled
import ViveProofs.Renderer.Objects.Motion.Unit
import Vive.C.Objects.Motion.Configured
import Vive.Compiler.Rendered.ObjectProfiles

namespace ViveProofs.Renderer.Objects
namespace Profile
open Vive Core Reference Native.ObjectC.Machine
open Compiler.Rendered.ObjectProfiles (Workers Export)
open C.Preprocessor (Settings Defines)
open C.Objects.Machine (Bases)
open Optimization (Completed)

variable {p : Checked} {l : Native.Lowering} (c : Compiler.Rendered.ObjectProfiles.Workers p l root u)
variable (cfg : Settings) (defs : Defines)

abbrev execute (l : Native.Lowering) (root : String) (cfg : Settings) (defs : Defines) (u : C.TranslationUnit)
    (base : Bases) (args : Slots) (m : Memory) (fuel : Nat) :=
  C.Objects.Motion.workerAt cfg defs u (l.toModule.symbol root) base fuel (arguments args) m.regions

abbrev selected (fuel : Nat) (base : Bases) (args : Slots) (m : Memory) :=
  C.Objects.Motion.state (c.unit (C.Preprocessor.Speed.enabled defs)) (l.toModule.symbol root) base fuel (arguments args) m.regions

abbrev usual (fuel : Nat) (base : Bases) (args : Slots) (m : Memory) :=
  C.Objects.Group.state (c.unit false) (l.toModule.symbol root) base fuel (arguments args) m.regions

theorem configured (fuel : Nat) : execute l root cfg defs u base args m fuel = (selected c defs fuel base args m).visible := by
  simp [execute,C.Objects.Motion.workerAt,c.configured cfg defs,C.Objects.Motion.run,selected]

theorem activations (init : Initial c.baseline base args m) (policy : RunPolicy) (fuel : Nat) :
    let im := c.baseline.link.image
    ∃ k, k ≤ fuel ∧ fuel ≤ 2*k+1 ∧ Motion.Together (selected c defs fuel base args m) (usual c k base args m) ∧
      ∃ t, Group.Snapshot im c.baseline.link.target.notes policy base (Group.first im args m) k t (usual c k base args m) := by
  obtain ⟨i,lo,hi,same⟩ := Motion.forward (sym := l.toModule.symbol root) (base := base) (s := arguments args)
    (m := m.regions) (c.linked (C.Preprocessor.Speed.enabled defs)) fuel
  exact ⟨i,lo,hi,same,Objects.activations c.baseline init policy i⟩

theorem referent {i : Nat} (init : Initial c.baseline base args m)
    (stable : c.baseline.link.image.allPointers)
    (at_ : selected c defs fuel base args m = .go ac f stack)
    (ptr : f.slots[i]?.join = some (.loan a)) :
    C.Objects.Machine.slot f.slots (stack.map C.Objects.Group.Saved.slots) a.depth a.slot = some a.backing.datum := by
  obtain ⟨_,_,_,same,_⟩ := activations c defs init {} fuel
  obtain ⟨_,_,a',pos,stack_,_⟩ := same.position at_
  have bound := Objects.referent c.baseline init stable pos (f := Motion.mapped a' f) ptr
  rwa [stack_]

theorem defined (init : Initial c.baseline base args m) (fuel : Nat) :
    execute l root cfg defs u base args m fuel ≠ .undefined := by
  rw [configured c]
  obtain ⟨i,_,_,same,_⟩ := activations c defs init {} fuel
  exact fun h => Objects.defined c.baseline init i (same.failed.mp h)

theorem agrees (base : Bases) (args : Slots) (m : Memory) :
    (∃ fuel, execute l root cfg defs u base args m fuel = .returned flag cells heap) ↔
    ∃ fuel, Objects.execute l root (c.unit false) base args m fuel = .returned flag cells heap := by
  simp only [configured c]
  exact Motion.results (c.linked (C.Preprocessor.Speed.enabled defs)) _

/-- The C worker selected by the actual macro definitions and the
    original source have the same terminating observations. -/
theorem returns (init : Initial c.baseline base args m) (policy : RunPolicy) :
    (∃ fuel cells, execute l root cfg defs u base args m fuel = .returned ok cells bytes ∧
      outputs c.baseline.link.image.proc.decl ok cells = values) ↔
    ∃ final slots, Completed p c.baseline.link.original policy args m (some (ok,slots)) final ∧
      bytes = final.regions ∧ represent slots = values := by
  rw [← Objects.returns c.baseline init policy]
  constructor
  · rintro ⟨k,s,match_,val⟩
    obtain ⟨i,cold⟩ := (agrees c cfg defs base args m).mp ⟨k,match_⟩
    exact ⟨i,s,cold,val⟩
  · rintro ⟨k,s,match_,val⟩
    obtain ⟨i,hot⟩ := (agrees c cfg defs base args m).mpr ⟨k,match_⟩
    exact ⟨i,s,hot,val⟩

theorem faults (init : Initial c.baseline base args m) (policy : RunPolicy) :
    (∃ fuel cells, execute l root cfg defs u base args m fuel = .fault cells bytes) ↔
      ∃ final, Completed p c.baseline.link.original policy args m none final ∧ bytes = final.regions := by
  rw [← Objects.faults c.baseline init policy,exists_comm]
  have same (cells : C.Objects.Machine.Slots) :
      (∃ fuel, execute l root cfg defs u base args m fuel = .fault cells bytes) ↔
      ∃ fuel, Objects.execute l root (c.unit false) base args m fuel = .fault cells bytes := by
    simp only [configured c]
    exact Motion.faults (c.linked (C.Preprocessor.Speed.enabled defs)) _
  simp only [same]
  exact exists_comm

end Profile

end ViveProofs.Renderer.Objects
