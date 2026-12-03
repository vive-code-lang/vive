-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.Tuple

/-!
# Selecting a verified tuple from the issued export

The direct path validates the worker against the original selected
graph. The reconstructed path uses the supplied lowering and the
shared optimizer certificate. Both return a typed result with an
explicit account of its source graph.
-/

namespace Vive.Compiler.RenderedFloating.Hosted

open Core
open Rendered (Request)

inductive Origin (p : Checked) (n : String) : Checked → CheckedProc → Type where
  | direct : Origin p n p target
  | optimized (check : Comparison p q n target) : Origin p n q target

def Origin.changed (o : Origin p n q target) := o matches .optimized _

structure TupleArtifact (p : Checked) (name : String) (output : Result C.Export) where
  target : Checked
  call : IssuedTuple target name output
  origin : Origin p name target call.image.proc

def tupleProduct (p : Checked) (name : String) (output : Result C.Export)
    (candidate : Thunk (Result Native.Lowering)) : Result (TupleArtifact p name output) := do
  let _ ← output
  if let .ok c := readTuple p name output then return ⟨p,c,.direct⟩
  let l ← candidate.get
  let c ← compareTuple p l.graph name output (Optimization.choices l)
  return ⟨c.target,c.artifact,.optimized c.proof⟩

def tuple (input source : Checked) (name : String) (req : Request) :=
  tupleProduct source name (req.emit input name) (Thunk.mk fun _ => do return (← req.prepare source name).lowering)

end Vive.Compiler.RenderedFloating.Hosted
