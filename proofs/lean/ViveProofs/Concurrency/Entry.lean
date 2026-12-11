-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Core.KeyLower
import Vive.Core.Result.Attach

namespace ViveProofs.Concurrency
open Vive.Core

/-- The claim holds for the worker graph prepared from these source files. -/
def ForEntry (files : Vive.Source.Files) (name : String) (claim : Checked → Prop) :=
  ∃ program graph deps, Vive.Compiler.fromFiles files = .ok program ∧
    program.prepareRoots name = .ok (graph,deps) ∧ claim graph

def certifyEntry {Plan : Checked → Type} (files : Vive.Source.Files) (name : String)
    (certify : (graph : Checked) → Result (Plan graph)) :
    Result (PLift (ForEntry files name fun graph => Nonempty (Plan graph))) := do
  let ⟨program,loaded⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  let ⟨(graph,deps),roots⟩ ← Result.attach (program.prepareRoots name)
  let plan ← certify graph
  return ⟨program,graph,deps,loaded,roots,⟨plan⟩⟩

end ViveProofs.Concurrency
