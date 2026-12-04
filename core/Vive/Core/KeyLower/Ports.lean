-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap
import Vive.Core.Check.Contract
import Vive.Core.Check.Visibility

/-! The external argument layout of a declaration determines the sequence of host values it consumes. -/
namespace Vive.Core.KeyLower
open Result

structure Port where
  name : String
  ty : Ty
  live : Bool

def port (s : Slot) : Port := ⟨s.name,s.ty,s.live⟩

def ports (d : Proc) := d.args.map port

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

theorem expected_map (spec : MapSpec) (name origin loc v body) :
    declaredPorts (spec.procedure name origin loc v body) = ports (spec.procedure name origin loc v body) := by
  rw [map_ports]
  simp only [declaredPorts]
  cases ip : spec.inPlace <;> cases body <;> simp [MapSpec.procedure,ip,Id.run]

theorem public_ports (h : Admission.Preserved d q) : ports q = ports d := by unfold Admission.Preserved at h; rw [h]; rfl

theorem declared_ports (rs : List Record) (d : Proc) : ports (Admission.declaredContract rs d) = ports d := by
  unfold Admission.declaredContract
  split <;> try rfl
  simp only [ports,Admission.contract,Admission.uses,List.map_map,Function.comp_def]
  rfl

end Vive.Core.KeyLower
