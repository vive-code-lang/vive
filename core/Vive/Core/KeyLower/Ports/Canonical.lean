-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Ports.Expansion
import Vive.Core.Check.Declared.Working.Published
import Vive.Core.Check.Contract
import Vive.Core.Check.Visibility

/-! A reissued byte map has the same public argument layout as its original checked declaration. -/
namespace Vive.Core.KeyLower
open Result

theorem public_ports (h : Admission.Preserved d q) : ports q = ports d := by unfold Admission.Preserved at h; rw [h]; rfl

theorem declared_ports (rs : List Record) (d : Proc) : ports (Admission.declaredContract rs d) = ports d := by
  unfold Admission.declaredContract
  split <;> try rfl
  simp only [ports,Admission.contract,Admission.uses,List.map_map,Function.comp_def]
  rfl

namespace Ports

open Check Admission

def Canonical (d : Proc) := declaredPorts d = ports d

private theorem installed (input : All ds) (h : ProcedureScope.bind ds stable = .ok scope) : All scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact input d member

private theorem published (h : Publication scope d q) (data : Coherent d) : Canonical q := by
  cases h with
  | ordinary kind eq _ mapping =>
    have same := public_ports eq
    unfold Canonical declaredPorts
    split <;> try rfl
    cases spec_ : q.byteMap
    · rfl
    rename_i spec
    obtain ⟨v,found,renamed⟩ := mapping _ spec_
    have layout := (data _ found (Bool.eq_false_iff.mpr kind)).1
    change mapPorts spec = ports q
    rw [renamed,remap_ports,←layout]
    exact same.symm
  | family kind _ run mem =>
    have no := Option.not_isSome_iff_eq_none.mp (Working.no_map run)
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [Canonical,declaredPorts,no]

private theorem bound (done : bindBodies p false {} none = .ok unit) (mem : d ∈ unit.source.procs) : Canonical d := by
  obtain ⟨t⟩ := scope_trace done
  have ok : All t.expanded := by
    intro q hit
    obtain ⟨_,_,read⟩ := mapM_produced t.expand hit
    exact expand read
  have before := parallel ok t.providers
  have after := slices t.split before
  obtain ⟨s,hit,shape⟩ := t.owned mem
  exact published shape (installed after t.bind s hit)

private theorem declared (h : Canonical d) : Canonical (declaredContract rs d) := by
  have map_ : (declaredContract rs d).byteMap = d.byteMap := by unfold declaredContract; split <;> rfl
  have family : (declaredContract rs d).floatFamily = d.floatFamily := by unfold declaredContract; split <;> rfl
  simpa only [Canonical,declaredPorts,map_,family,declared_ports] using h

theorem accepted (done : Vive.Core.check src = .ok p) (mem : q ∈ p.procs) : Canonical q.decl := by
  obtain ⟨o,ok⟩ := check_bodies done
  obtain ⟨_,before,same,_⟩ := ok.bound
  obtain ⟨d,hit,eq⟩ := ok.contract mem
  change Canonical (contract q.decl)
  rw [eq]
  exact declared (bound before (same.symm ▸ hit))

end Ports
end Vive.Core.KeyLower
