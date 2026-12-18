-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Frames
import ViveProofs.Optimization.Naming.Fixed

/-! At visited sites the SSA inventory is the raw instruction footprint. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
abbrev cfg (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) := configuration d code calls (fun _ => [])

abbrev effect (d : Proc) (calls : Signatures) (pc : Nat) (ins : Vive.Core.Instr) :=
  footprint (deferredResult d) pc ins (returned d ins) (cleanup d) calls (fun _ => [])

variable {d : Proc} {code : Array Vive.Core.Instr} {calls : Signatures} {pc : Nat}

theorem width : (cfg d code calls).entry.size = d.slots.length := by
  change (d.slots.toArray.map (·.live)).size = _
  simp

theorem reaches (h : ProcFlow.Visited code pc) (inside : pc < code.size) : (active code)[pc]?.getD false = true := by
  rw [(active_iff (by omega)).mpr ⟨inside,h⟩]; rfl

theorem effect_at (h : ProcFlow.Visited code pc) (found : code[pc]? = some ins) :
    (cfg d code calls).effects[pc]! = effect d calls pc ins := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  change (collect (deferredResult d) code (active code) (returned d) (cleanup d) calls (fun _ => [])).1[pc]! = _
  rw [getElem!_def,←Array.getElem?_toList,collected]
  simp [inside,atPC,reaches h inside,getElem!_def,found]

end ViveProofs.Optimization.Naming.Availability
