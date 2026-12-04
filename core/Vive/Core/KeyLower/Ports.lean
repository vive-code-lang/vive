-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap
import Vive.Core.Check.Contract
import Vive.Core.Check.Visibility
import Vive.Core.Check.Names

/-! The external argument layout of a declaration determines the sequence of host values it consumes. -/
namespace Vive.Core.KeyLower
open Result

structure Port where
  name : String
  ty : Ty
  live : Bool
  publishes : Bool

def port (yes : List String) (s : Slot) : Port := ⟨s.name,s.ty,s.live,!s.live && yes.contains s.name⟩

def ports (d : Proc) := d.args.map (port d.yes)

def mapPorts (spec : MapSpec) := ports (spec.procedure "" "" "" false false)

theorem map_ports (spec : MapSpec) (name origin loc v body) :
    ports (spec.procedure name origin loc v body) = mapPorts spec := by
  unfold mapPorts ports
  cases ip : spec.inPlace <;> cases body <;>
    simp [MapSpec.procedure,ip,Id.run,port,List.map_map,Function.comp_def]

theorem remap_ports (spec : MapSpec) (target : String) : mapPorts {spec with mapper := target} = mapPorts spec := by
  unfold mapPorts ports
  have same : ({spec with mapper := target} : MapSpec).inPlace = spec.inPlace := rfl
  cases ip : spec.inPlace <;> simp [MapSpec.procedure,ip,Id.run,same]

def declaredPorts (d : Proc) := if d.floatFamily then ports d else d.byteMap.elim (ports d) mapPorts

theorem public_ports (h : Admission.Preserved d q) : ports q = ports d := by unfold Admission.Preserved at h; rw [h]; rfl

theorem declared_ports (rs : List Record) (d : Proc) : ports (Admission.declaredContract rs d) = ports d := by
  unfold Admission.declaredContract
  split <;> try rfl
  simp only [ports,Admission.contract,Admission.uses,List.map_map,Function.comp_def]
  rfl

def DistinctPorts (d : Proc) := (d.args.map (·.name)).Nodup

/-- Copying value arguments can extend the retained exit names.
    Every added name denotes a live input. -/
theorem copied_ports (run : ValueInputs.copyInputs d names = .ok q) (distinct : DistinctPorts d) :
    ports q = ports d := by
  obtain ⟨⟨_,_⟩,loop,done⟩ := bind_ok run
  have live : ∀ n ∈ names, ∃ arg, d.args.find? (·.name == n) = some arg ∧ arg.live := by
    refine Result.each (p:=fun n => ∃ arg, d.args.find? (·.name == n) = some arg ∧ arg.live) loop ?_
    intro n _ _ step
    split at step <;> try contradiction
    rename_i arg found
    split at step <;> try contradiction
    rename_i ready
    cases step
    exact ⟨⟨_,rfl⟩,arg,found,ready⟩
  cases done
  apply List.map_congr_left
  intro s member
  by_cases input : s.live
  · simp [port,input]
  have absent : s.name ∉ names := by
    intro used
    obtain ⟨arg,find,held⟩ := live _ used
    have hit := findDecl?_named distinct member
    rw [findDecl?_eq] at hit
    have eq := Option.some.inj (find.symm.trans hit)
    exact input (eq ▸ held)
  have eq : (d.yes ++ names.filter (!d.yes.contains ·)).contains s.name = d.yes.contains s.name :=
    Bool.eq_iff_iff.mpr (by simp [absent])
  simp only [port,eq]

end Vive.Core.KeyLower
