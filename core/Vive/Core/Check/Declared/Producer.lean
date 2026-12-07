-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeBodies
import Vive.Core.Check.Declared.HomeSlices
import Vive.Core.Check.Visibility

/-! Ordinary admission establishes the declarative typing signature of
    every published procedure, including generated and foreign declarations. -/
namespace Vive.Core.Check.Homes
open Result

private theorem published (h : Admission.Publication scope d q) (clean : Clean d) : Clean q := by
  cases h with
  | ordinary _ shape => rw [shape]; exact clean
  | family _ _ made hit =>
    obtain ⟨v,_,made⟩ := bind_ok made
    obtain ⟨body,_,made⟩ := bind_ok made
    cases made
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
    simp only [Clean,free_map]
    exact clean

theorem bound (done : Admission.bindBodies p mode {} none = .ok unit) (initial : mode → Clear p.procs) :
    Clear unit.source.procs := by
  obtain ⟨t⟩ := Admission.scope_trace done
  have ok : Clear t.expanded := by
    intro q hit
    obtain ⟨d,mem,read⟩ := mapM_produced t.expand hit
    exact expand read (fun h => initial h d mem)
  have before := parallel ok t.providers
  have after : Clear t.lowered.procs := by
    cases mode
    · exact slices t.split before
    · rw [t.rechecked.1]; exact before
  have ps := installed after t.bind
  intro d hit
  obtain ⟨src,mem,shape⟩ := t.owned hit
  exact published shape (ps src mem)

theorem Clean.valid (ok : Clean d) : Valid rs d.layoutSite (cells d) := by
  apply valid_plain
  simp only [cells,List.forall_mem_map]
  exact free_append.mpr ok

end Vive.Core.Check.Homes

namespace Vive.Core
open Check.Homes Typing

theorem Admission.Origin.Produces.declared {o : Admission.Origin} (ok : o.Produces program mode excluded p)
    (initial : mode → Clear program.procs) (mem : q ∈ p.procs) : Signature (env p q.decl plan) := by
  obtain ⟨b,linked,same,_⟩ := ok.bound
  have inputs := Check.Homes.bound linked initial
  rw [same] at inputs
  exact ok.signature mem (produced ok (fun d h => (inputs d h).valid) mem)

/-- An accepted program's full callable inventory satisfies the typing
    signature, including every field projection's type and earlier parent. -/
theorem check_signatures (done : check program = .ok p) : ∀ q ∈ p.procs, ∀ plan, Signature (env p q.decl plan) := by
  intro q mem plan
  obtain ⟨_,accepted⟩ := check_bodies done
  exact accepted.declared (by simp) mem

theorem KeyLower.ConcreteImage.recheck_signature_of_clean {image : KeyLower.ConcreteImage} (done : image.recheck = .ok p)
    (plain : Clear image.program.procs) (mem : q ∈ p.procs) : Signature (env p q.decl plan) := by
  obtain ⟨_,accepted⟩ := image.recheck_bodies done
  exact accepted.declared (fun _ => plain) mem

end Vive.Core
