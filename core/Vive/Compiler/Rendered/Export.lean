-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Lowering
import Vive.Compiler.Rendered.Artifact
import Vive.Compiler.Rendered.Request

/-! Bind a public worker certificate to the output of a native request. -/
namespace Vive.Compiler.Rendered
open Core

def Candidate.from (l : Thunk (Result Native.Lowering)) : Candidate where
  graph := Thunk.mk fun _ => l.get.map (·.graph)
  choices := Thunk.mk fun _ => l.get.toOption.elim [] Optimization.choices

def Request.candidate (r : Request) (source : Checked) (root : String) :=
  Candidate.from (Thunk.mk fun _ => (r.prepare source root).map (·.lowering))

abbrev ExportCall (input source : Checked) (root : String) (req : Request) (mode := Groups.Mode.single) :=
  Artifact source root (req.emit input root) mode.family

def readExport (input source : Checked) (root : String) (req : Request)
    (types := Typing.certify source root) (mode := Groups.Mode.single) : Result (ExportCall input source root req mode) :=
  let plan := req.candidate source root
  readArtifact source root (req.emit input root) plan.graph types plan.choices mode

end Vive.Compiler.Rendered
