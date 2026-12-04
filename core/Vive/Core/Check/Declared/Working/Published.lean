-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Working.Slices
import Vive.Core.Check.Visibility
import Vive.Core.Check.Contract

/-! Public formals for private value and staged result bindings survive declaration processing and float specialization. -/
namespace Vive.Core.Check.Working
open Result ValueInputs

private theorem no_map (ok : floatImplementations scope d = .ok vs) : ¬ d.byteMap.isSome := by
  obtain ⟨_,get,_⟩ := bind_ok ok
  have pass := of_mapError (show Except.mapError _ _ = .ok _ from get)
  obtain ⟨_,_,pass⟩ := bind_ok pass
  cases map_ : d.byteMap
  · simp
  simp [map_] at pass
  contradiction

private theorem published (h : Admission.Publication scope d q) (ok : Initial true d) : Registered q := by
  cases h with
  | ordinary kind shape =>
    rw [shape]
    exact ok.resolve_right (fun e => kind e.1)
  | family _ _ made hit =>
    have reg := ok.resolve_right (fun e => no_map made e.2)
    obtain ⟨v,_,made⟩ := bind_ok made
    obtain ⟨body,_,made⟩ := bind_ok made
    cases made
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
    simp only [Registered,List.map_map,Function.comp_def]
    exact reg

def RegisteredAll (ds : List Proc) := ∀ d ∈ ds, Registered d

theorem bound (done : Admission.bindBodies p mode {} none = .ok unit) (initial : mode → RegisteredAll p.procs) :
    RegisteredAll unit.source.procs := by
  obtain ⟨t⟩ := Admission.scope_trace done
  have ok : All mode t.expanded := by
    intro q hit
    obtain ⟨d,mem,read⟩ := mapM_produced t.expand hit
    exact expand read (fun h => initial h d mem)
  have before := parallel ok t.providers
  have after : All true t.lowered.procs := by
    cases mode
    · exact slices t.split before
    · rw [t.rechecked.1]; exact before
  have ps := installed after t.bind
  intro d hit
  obtain ⟨src,mem,shape⟩ := t.owned hit
  exact published shape (ps src mem)

private theorem declared (reg : Registered d) : Registered (Admission.declaredContract rs d) := by
  simp only [Admission.declaredContract]
  split <;> try exact reg
  simp only [Registered,Admission.contract,Admission.uses,List.map_map,Function.comp_def]
  exact reg

theorem accepted (done : Vive.Core.check p = .ok graph) (hit : q ∈ graph.procs) : Registered q.decl := by
  obtain ⟨o,ok⟩ := check_bodies done
  obtain ⟨unit,run,eq,_⟩ := ok.bound
  obtain ⟨d,mem,same⟩ := ok.contract hit
  change Registered (Admission.contract q.decl)
  rw [same]
  exact declared (bound run (by simp) d (eq.symm ▸ mem))

end Vive.Core.Check.Working
