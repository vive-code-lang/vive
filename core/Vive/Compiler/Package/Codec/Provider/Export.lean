-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Floating
import Vive.Core.IR.NativeLeaf
import Vive.Core.IR.CCall

/-! Native leaves and provider effects shared by file and package contracts. -/
namespace Vive
open Lean Core

deriving instance ToJson for Assembly.Arch, Assembly.Register, Assembly.CpuBit, Assembly.InputMode

-- Runtime selectors have their own keys so older readers cannot
-- mistake them for compiler guards.
instance : ToJson Assembly.Feature where
  toJson
    | .compiler name probe => Json.mkObj [("macroName",toJson name),("probe",toJson probe)]
    | .cpu name => Json.mkObj [("cpu",toJson name)]
    | .hwcap name flag ext => Json.mkObj [("hwcap",Json.mkObj
        [("macroName",toJson name),("flag",toJson flag),("extension",toJson ext)])]

-- A constrained template carries the operand locations with its text.
-- A plain instruction array denotes register inputs.
instance : ToJson Assembly.Variant where
  toJson v :=
    let text := toJson v.instructions
    let modes := v.inputModes
    let body := if modes.isEmpty then text
      else if modes.all (·.2 == .rm) then Json.mkObj [("rm",toJson (modes.map Prod.fst)),("text",text)]
      else Json.mkObj [("inputs",toJson modes),("text",text)]
    Json.mkObj [("arch",toJson v.arch),("features",toJson v.features),("clobbers",toJson v.clobbers),("instructions",body)]

-- The object carries the physical declaration. An explicit pair preserves a
-- field loan even when its words spell an intrinsic operation.
instance : ToJson RegionOp where
  toJson op :=
    let (address,extent) := op.fields
    if (op matches .lend ..) && !(RegionOp.ofFields address extent matches .lend ..) then
      toJson (address,extent)
    else Json.mkObj [("address",toJson address),("extent",toJson extent)]

deriving instance ToJson for Effects.Wait, Effects.Provider, Effects.Identity,
  Effects.Event, Effects.Node, Effects.Flow, ForeignMode, CastEvaluation, ExpressionPolicy,
  AmbientOp, ReadTrigger, ConditionalRead, OwnerRead, LinkedWorker, LinkedCall, NativeLeaf, Foreign.CType, Foreign.CInput,
  Foreign.CResult, Foreign.CCall

end Vive
