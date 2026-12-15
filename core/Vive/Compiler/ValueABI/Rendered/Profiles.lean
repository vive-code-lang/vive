-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Artifact
import Vive.Compiler.Rendered.Motion

/-! Resolve the same tuple wrapper in the two preprocessed units.
    The first worker has a checked source path. Each other parsed
    worker is related to its counterpart by a profile proof. -/
namespace Vive.Compiler.ValueABI.Rendered
open Core C.Scalar
open Compiler.Rendered.Groups (Mode)
open Compiler.Rendered.Motion (Partner partner)

structure Profiled (sig : Schema) (source : Checked) (root : String) (style : Bool) (action : Result C.Export)
    (mode : Mode := .single) where
  cold : Artifact sig source root style (Compiler.Rendered.Target.output false action) mode
  other : Partner action cold.call.product cold.call.text cold.call.public_.adapter.target

def profiled (sig : Schema) (source target : Checked) (root : String) (style : Bool) (action : Result C.Export)
    (types := Typing.certify source root) (mode : Mode := .single) (choices : List Optimization.Worker := []) :
    Result (Profiled sig source root style action mode) := do
  let output := Compiler.Rendered.Target.output false action
  let cold ← (← verify sig source target root style output types mode choices).artifact
  let call := cold.call
  return ⟨cold,← partner action call.product call.text call.public_.adapter.target⟩

abbrev Both (sig : Schema) (input source : Checked) (root : String) (req : Compiler.Rendered.Request) (mode : Mode := .single) :=
  Profiled sig source root (req.options.valueRoots.contains req.symbol) (req.emit input root) mode

def readBoth (sig : Schema) (input source : Checked) (root : String) (req : Compiler.Rendered.Request) (mode : Mode := .single) :
    Result (Both sig input source root req mode) := do
  let l := (← req.prepare source root).lowering
  profiled sig source l.graph root (req.options.valueRoots.contains req.symbol) (req.emit input root)
    (mode := mode) (choices := Optimization.choices l)

end Vive.Compiler.ValueABI.Rendered
