-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Compiler.ValueABI.Rendered

/-! A complete value export with a checked path from its selected
original worker to its actual emitted C definition. -/
namespace Vive.Compiler.ValueABI.Rendered
open Core
open Vive.Compiler.Rendered.Groups (Mode)
variable {sig : Schema}

structure Artifact (sig : Schema) (source : Checked) (root : String) (style : Bool) (action : Result C.Export) (mode : Mode := .single) where
  graph : Checked
  call : Call sig graph root style action mode
  origin : Origin source graph root sig.arity sig.width

def Witness.artifact (w : Witness sig source target root style action mode) : Result (Artifact sig source root style action mode) :=
  match w with
  | .direct call => .ok ⟨source,call,call.body.origin⟩
  | .optimized code via => .ok ⟨code.target.graph,code.call,via⟩
  | .intermediate _ why => .error why.reason

abbrev Export (sig : Schema) (input source : Checked) (root : String) (req : Compiler.Rendered.Request) (mode : Mode := .single) :=
  Artifact sig source root (req.options.valueRoots.contains req.symbol) (req.emit input root) mode

/-- Issue the public export from the input and inspect it against
the original graph selected by the lexical reader. -/
def readExport (sig : Schema) (input source : Checked) (root : String)
    (req : Compiler.Rendered.Request) (mode : Mode := .single) : Result (Export sig input source root req mode) := do
  let target := (← req.prepare source root).lowering
  (← verify sig source target.graph root (req.options.valueRoots.contains req.symbol) (req.emit input root) (mode := mode)
    (choices := Optimization.choices target)).artifact

end Vive.Compiler.ValueABI.Rendered
