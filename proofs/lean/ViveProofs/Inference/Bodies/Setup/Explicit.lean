-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Source

/-! Written headers describe all initial answers when every
    position is explicit. This holds for every procedure body. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification slot reference)

def Declared (s : Headers.Schema) (a : Headers.Address) (ty : Ty) := slot s.plans a = some (some ty)
def Explicit (s : Headers.Schema) := ∀ a, slot s.plans a ≠ some none

theorem annotated (prep : prepare work env ext ts = .ok checker) (ins : Installation checker.problem z)
    (wrote : Declared (specification work env ts) a ty) : Known z a ty := by
  unfold Declared at wrote
  change slot (Headers.planned work env) a = _ at wrote
  rw [←(Headers.prepared prep).rows,Headers.slot_reference] at wrote
  obtain ⟨i,found,raw⟩ := Option.map_eq_some.mp wrote
  rw [←(Headers.prepared prep).catalog.frame.read] at raw
  exact (ins.known i found ty).mpr (ins.retains.known raw)

theorem Explicit.supplies (h : Explicit (specification work env ts)) :
    Headers.Supplies work env ts (Declared (specification work env ts)) := by
  intro ext checker z prep run a t
  have ins := installation (Headers.prepared prep).catalog run
  refine ⟨?_,annotated prep ins⟩
  intro read
  cases wrote : slot (specification work env ts).plans a with
  | some val =>
    cases val with
    | none => exact (h a wrote).elim
    | some ty =>
      have eq := Option.some.inj ((annotated prep ins wrote).symm.trans read)
      exact eq ▸ wrote
  | none =>
    obtain ⟨i,found,_⟩ := Option.bind_eq_some.mp read
    rw [ins.ref] at found
    change slot (Headers.planned work env) a = _ at wrote
    rw [←(Headers.prepared prep).rows,Headers.slot_reference,found] at wrote
    cases wrote

theorem explicit_iff (h : Explicit (specification work env ts))
    (src : Profile (specification work env ts) work (Declared (specification work env ts))) :
    (∃ rows out, Computes work env ext ts rows out) ↔ Headers.LegalHeaders work env ext ∧
      Admissible (specification work env ts) work (Declared (specification work env ts)) :=
  computes_iff h.supplies src

end ViveProofs.Inference.Bodies.Setup
