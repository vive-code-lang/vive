-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.External.Wrapper
import ViveProofs.Renderer.Control.Provider

/-! At a public call the only difference between physical and
    projected execution is the spelling of an active label. Final
    stores, service states, refusal and undefined behavior coincide. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control

inductive Preserved : Status → Status → Prop where
  | running : Preserved (.running ⟨l,s⟩) (.running ⟨k,s⟩)
  | returned : Preserved (.returned b s) (.returned b s)
  | undefined : Preserved .undefined .undefined

theorem Preserved.same (s : Status) : Preserved s s := by
  cases s <;> constructor

theorem Preserved.returns (h : Preserved a b) : a = .returned ok s ↔ b = .returned ok s := by
  cases h <;> simp

theorem Preserved.defined (h : Preserved a b) : a ≠ .undefined ↔ b ≠ .undefined := by
  cases h <;> simp

theorem Preserved.finish (h : Preserved x y) (a : Adapter) :
    Preserved (a.finish i s x) (a.finish i s y) := by
  cases h with
  | running => exact .running
  | undefined => exact .undefined
  | returned => exact .same _

theorem view (s : Program.State) : Preserved (logical s).view s.view := by
  cases s <;> constructor

theorem entry (w : Worker) :
    Program.State.running (normalized w) ⟨(normalized w).entry,s⟩ [] = logical (.running w ⟨w.entry,s⟩ []) := by
  simp [logical,Layout.exit]

theorem unit (w : Worker) :
    Preserved (Program.inUnit xs (normalized w) n s) (Program.inUnit xs w n s (Worker.physical xs)) := by
  unfold Program.inUnit
  rw [entry,program]
  exact view _

theorem preflight (a : Adapter) (w : Worker) : a.start (normalized w) vals caller = a.start w vals caller := by
  simp [Adapter.start,Adapter.Calls]

theorem publicCall (a : Adapter) (w : Worker) :
    Preserved (a.invoke (normalized w) vals dst caller n xs) (a.invoke w vals dst caller n xs (Worker.physical xs)) := by
  unfold Adapter.invoke
  rw [preflight]
  cases a.start w vals caller with
  | error s => exact .same s
  | ok _ => exact (unit w).finish _

theorem public_ (wrapper worker : String) :
    Preserved (runExport wrapper worker vals dst caller n xs)
      (runExport wrapper worker vals dst caller n xs Parser.parsePhysical) := by
  simp only [runExport,parse]
  cases Parser.parseAdapter wrapper with
  | none => cases Parser.parsePhysical worker <;> exact .undefined
  | some a =>
    cases Parser.parsePhysical worker with
    | none => exact .undefined
    | some w => exact publicCall a w

abbrev physicalExport (u : Vive.C.Export) (provider : Foreign.Service σ) (args : List Int) (dst : Nat)
    (caller : Store) (fuel : Nat) (start : σ) :=
  Shared.External.runExport u provider args dst caller fuel start (Worker.physical u.unit.definitions)

abbrev Same (a b : Status × σ) := Preserved a.1 b.1 ∧ a.2 = b.2

theorem exported (u : Vive.C.Export) (provider : Foreign.Service σ) (args : List Int) (dst : Nat)
    (caller : Store) (fuel : Nat) (start : σ) :
    Same (Foreign.runExport u provider args dst caller fuel start) (physicalExport u provider args dst caller fuel start) := by
  let xs := u.unit.definitions
  simp only [physicalExport,Renderer.Shared.External.export_eq,Foreign.runExport,resolved]
  cases u.unit.definitions.getLast?.bind Parser.parseAdapter with
  | none => exact ⟨.undefined,rfl⟩
  | some a =>
    simp only []
    cases Worker.physical u.unit.definitions a.target with
    | none => exact ⟨.undefined,rfl⟩
    | some w =>
      simp only [Option.map,preflight]
      cases a.start w args caller with
      | error r => exact ⟨.same _,rfl⟩
      | ok init =>
        have eq := service xs provider (.running w ⟨w.entry,init⟩ [],start) fuel
        change Foreign.run xs provider fuel (logical _,start) = _ at eq
        simp only [entry]
        rw [eq]
        exact ⟨(view _).finish _,rfl⟩

theorem export_iff (u : Vive.C.Export) (provider : Foreign.Service σ) :
    Foreign.runExport u provider args dst caller fuel start = (.returned ok s,final) ↔
      physicalExport u provider args dst caller fuel start = (.returned ok s,final) := by
  have h := exported u provider args dst caller fuel start
  simp only [Prod.ext_iff,h.1.returns,h.2]

end ViveProofs.Renderer.Control
