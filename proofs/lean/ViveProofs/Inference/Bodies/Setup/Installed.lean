-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Selection
import ViveProofs.Inference.Persistence.Store

/-! Private-input installation constrains each prepared slot
    individually. Every source family that respects these
    answers has a representative in the installed store. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Catalog Family Address Realizes reference readPosition)

abbrev Answer := Address → Ty → Prop
def Extends (answer : Answer) (ρ : Family) := ∀ a t, answer a t → ρ a = t

def Known (q : Problem) (a : Address) (t : Ty) := readPosition q a = some t

structure Installation (q z : Problem) : Prop where
  state : z = {q with store := z.store}
  size : z.store.size = q.store.size
  valid : Valid z.store
  retains : Persistence.Retains q.store z.store
  independent : ∀ σ, (∀ i t, (z.store.typeOf i).1 = some t → σ i = t) → Model z.store σ

theorem installation (cat : Catalog q) (run : privateInputs ds q = .ok () z) : Installation q z := by
  have ok := Discovery.privateInputs_correct cat.frame.valid ds
  rw [run] at ok
  obtain ⟨state,size,rep⟩ := ok
  refine ⟨state,size,rep.valid,fun σ m => ((rep.models σ).mp m).1,?_⟩
  intro σ assigns
  apply (rep.models σ).mpr
  constructor
  · apply (cat.frame.assignments σ).mpr
    intro i t raw
    exact assigns i t ((rep.typeOf i t).mpr fun τ sat => (cat.frame.assignments τ).mp sat.1 i t raw)
  · intro i t hole allowed report
    exact assigns i t ((rep.typeOf i t).mpr fun τ sat => sat.2 i t hole allowed report)

theorem Installation.ref (h : Installation q z) : reference z = reference q := by rw [h.state]; rfl

theorem Installation.known (h : Installation q z) (i : Var) (raw : reference q a = some i) (t : Ty) :
    Known z a t ↔ (z.store.typeOf i).1 = some t := by simp [Known,readPosition, h.ref,raw]

theorem Installation.extends_ (h : Installation q z) (model : Model z.store σ) (map : Realizes q σ ρ) : Extends (Known z) ρ := by
  intro a t known
  obtain ⟨i,found,answer⟩ := Option.bind_eq_some.mp known
  rw [h.ref] at found
  rw [←map a i found]
  exact ((represents_model h.valid).typeOf i t).mp answer σ model

theorem Installation.realize (h : Installation q z) (cat : Catalog q) (family : Extends (Known z) ρ) :
    ∃ σ, Model z.store σ ∧ Realizes q σ ρ := by
  have old : Headers.Respects (Headers.index q) ρ := by
    intro addr ty slot
    rw [Headers.slot_reference] at slot
    obtain ⟨i,found,raw⟩ := Option.map_eq_some.mp slot
    rw [←cat.frame.read] at raw
    exact family _ _ ((h.known i found ty).mpr (h.retains.known raw))
  obtain ⟨base,_,realizes⟩ := cat.realize old
  let σ := fun i => (z.store.typeOf i).1.getD (base i)
  refine ⟨σ,h.independent σ (by intro i t known; simp [σ,known]),?_⟩
  intro a i found
  cases got : (z.store.typeOf i).1 with
  | none => simpa [σ,got] using realizes a i found
  | some t => simpa [σ,got] using (family a t ((h.known i found t).mpr got)).symm

theorem Installation.represents (h : Installation q z) (cat : Catalog q) (ρ : Family) :
    Extends (Known z) ρ ↔ ∃ σ, Model z.store σ ∧ Realizes q σ ρ :=
  ⟨h.realize cat,fun ⟨_,model,map⟩ => h.extends_ model map⟩

end ViveProofs.Inference.Bodies.Setup
