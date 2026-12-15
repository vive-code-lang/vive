-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Provider.Export

/-! Readers for archived native leaves and provider effects. -/
namespace Vive
open Lean Core
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance FromJson for Assembly.Arch, Assembly.Register, Assembly.CpuBit, Assembly.InputMode

instance : FromJson Assembly.Feature where
  fromJson? j := do
    if let .ok cpu := j.getObjVal? "cpu" then return .cpu (← cpu.getStr?)
    if let .ok cap := j.getObjVal? "hwcap" then
      return .hwcap (← cap.getObjValAs? _ "macroName") (← cap.getObjValAs? _ "flag") (← cap.getObjValAs? _ "extension")
    return .compiler (← j.getObjValAs? _ "macroName") (← j.getObjValAs? _ "probe")

instance : FromJson Assembly.Variant where
  fromJson? j := do
    let body ← j.getObjVal? "instructions"
    let (inputModes,instructions) ← if let .arr _ := body then pure ([],← fromJson? body)
      else if let .ok modes := body.getObjVal? "inputs" then pure (← fromJson? modes,← body.getObjValAs? _ "text")
      else
        let words ← body.getObjValAs? (List String) "rm"
        pure (words.map (·,Assembly.InputMode.rm),← body.getObjValAs? _ "text")
    let arch ← j.getObjValAs? Assembly.Arch "arch"
    let features ← j.getObjValAs? (List Assembly.Feature) "features"
    let clobbers ← j.getObjValAs? (List String) "clobbers"
    return {arch,features,clobbers,inputModes,instructions}

instance : FromJson RegionOp where
  fromJson? j := do
    if let .arr _ := j then
      let (address,extent) ← fromJson? (α := String × String) j
      return .lend address extent
    return .ofFields (← j.getObjValAs? _ "address") (← j.getObjValAs? _ "extent")

deriving instance FromJson for Effects.Wait, Effects.Provider, Effects.Identity,
  Effects.Event, Effects.Node, Effects.Flow, ForeignMode, CastEvaluation, ExpressionPolicy,
  AmbientOp, ReadTrigger, ConditionalRead, OwnerRead, LinkedWorker, LinkedCall, NativeLeaf, Foreign.CType, Foreign.CInput,
  Foreign.CResult, Foreign.CCall

end Vive
