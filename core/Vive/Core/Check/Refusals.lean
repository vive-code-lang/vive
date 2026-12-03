-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- Ordinary refusal edges before considering a known sparse vacancy.
    Serial dispatch can decline a launch under its execution policy.
    A source total fork sends each result to the same worker. -/
def Proc.mayRefuse (_ : Proc) (withoutErr : String → Bool) (_ : Nat) : Op → Bool
  | .call name _ _ [] => !withoutErr name
  | op => op.canTakeFailure

/-- An external policy can replace its generic default after admission.
    A selected concrete worker has no type parameters left to bind. -/
def Proc.fixedExit (d : Proc) (code : Array Instr) : Bool :=
  d.linkageOrigin.isNone && (!d.policyDefault || d.params.isEmpty) && d.withoutRefusal code

/-- Only the defining module can specialize an ordinary generic. Its
    name promises a refusal-free exit if all exact bindings do too. -/
def ProcedureBindings.fixedExits (bindings : ProcedureBindings) (quiet : String → Bool) :=
  bindings.hasDefault && bindings.targets.all (fun target => quiet target.2)

def MethodTable.fixedExits (methods : MethodTable) (quiet : Std.HashSet String) :=
  methods.foldl (fun names (name,bindings) =>
    if bindings.fixedExits quiet.contains then names else names.erase name) quiet

/-- The same name-based guarantees apply to replay and initial admission. -/
def Checked.withoutErr (program : Checked) : Std.HashSet String :=
  program.methods.fixedExits (program.procs.foldl (init := {}) fun names p =>
    if p.decl.fixedExit p.code then names.insert p.decl.name else names)

end Vive.Core
