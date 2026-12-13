-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap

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

theorem remap_ports (spec : MapSpec) (target : String) {issuer? : Option String} : mapPorts {spec with mapper := target,issuer?} = mapPorts spec := by
  unfold mapPorts ports
  have same : ({spec with mapper := target,issuer?} : MapSpec).inPlace = spec.inPlace := rfl
  cases ip : spec.inPlace <;> simp [MapSpec.procedure,ip,Id.run,same]

def declaredPorts (d : Proc) := d.byteMap.elim (ports d) mapPorts

def DistinctPorts (d : Proc) := (d.args.map (·.name)).Nodup

end Vive.Core.KeyLower
