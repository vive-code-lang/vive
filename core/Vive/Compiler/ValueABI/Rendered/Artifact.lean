-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered

/-! A complete value export with a checked path from its selected
original worker to its actual emitted C definition. -/
namespace Vive.Compiler.ValueABI.Rendered
open Core
variable {sig : Signature env fn}

structure Artifact (sig : Signature env fn) (source : Checked) (root : String) (style : Bool) (action : Result C.Export) where
  graph : Checked
  call : Call sig graph root style action
  origin : Origin source graph root sig.inputs.width sig.output.width

def Witness.artifact (w : Witness sig source target root style action) : Result (Artifact sig source root style action) :=
  match w with
  | .direct call => .ok ⟨source,call,call.body.origin⟩
  | .optimized code via => .ok ⟨code.target.graph,code.call,via⟩
  | .intermediate _ why => .error why.reason

abbrev Export (sig : Signature env fn) (input source : Checked) (root : String) (req : Compiler.Rendered.Request) :=
  Artifact sig source root (req.options.valueRoots.contains req.symbol) (req.emit input root)

/-- Issue the public export from the input and inspect it against
the original graph selected by the lexical reader. -/
def readExport (sig : Signature env fn) (input source : Checked) (root : String)
    (req : Compiler.Rendered.Request) : Result (Export sig input source root req) := do
  let target := (← req.prepare source root).lowering.graph
  (← verify sig source target root (req.options.valueRoots.contains req.symbol) (req.emit input root)).artifact

end Vive.Compiler.ValueABI.Rendered
