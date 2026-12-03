-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Fusion
import Vive.Core.Native.ScalarC.Group

/-! Reconstruct the branch region represented by a single assignment in
an emitted C worker. The matching rules verify the resulting expression
against the parsed block and replay the source arm. -/

namespace Vive.Compiler.Rendered.Literals
open Core Native.ScalarC Vive.C.Scalar

private def offer (q : CheckedProc) : Instr → Option Instr
  | .step (.cmp fn a b) y n => (LiteralBranches.find? q y n).map fun sel => Optimization.selected sel fn a b
  | _ => none

def assignments (q : CheckedProc) (written : Nat → Bool) : Option CheckedProc := Id.run do
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    if let some ins := offer q q.code[pc] then
      if written pc then
        code := code.set! pc ins
        changed := true
  return if changed then some (q.withCode code) else none

private def compact (q : CheckedProc) (w : Worker) :=
  (assignments q (fun pc => ((w.fetch (C.label pc)).bind Workers.assigned).isSome)).getD q

private def symbols (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : List (String × Worker) :=
  match Group.gather p unit.definitions name symbol with
  | .ok members => members.map fun x => (x.key.1,x.worker)
  | .error _ => (Worker.resolve unit.definitions symbol).toList.map (name,·)

/-- Propose a select only at a comparison whose emitted label has an
assignment. Higher priority branch decisions keep their original PCs. -/
def candidate (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Checked :=
  if p.procs.any (fun q => q.code.any (fun ins => (offer q ins).isSome)) then
    let workers := symbols p name symbol unit
    {p with procs := p.procs.map fun q =>
      (workers.find? (·.1 == q.decl.name)).elim q fun (_,w) => compact q w}
  else p

end Vive.Compiler.Rendered.Literals
