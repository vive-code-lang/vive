-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Formula.Source
import Vive.C.Floating.Ambient.Formula.Call
import Vive.Core.Native.FloatingC.Ambient.Reader

/-!
# Relating a native formula definition to the declared operation

The certificate names the original declaration and program, the
complete C function, its guard row, and the formula tree parsed
from the C tokens. Operand and result kinds agree in order, and
the definition uses the selected scope and call style. The only
literal adjustment expresses a negative finite bit constant as
the negation of its positive C hexadecimal token.
-/

namespace Vive.Core.Native.FloatingC.Ambient.Formula

open Vive.C.Floating.Ambient.Formula (Function readFunction required)
open Reference.Ambient.Formula (program?)

deriving instance DecidableEq for IEEE.FormulaResult, IEEE.Ambient.Formula.Program

abbrev Signature (d : Proc) (program : IEEE.Ambient.Formula.Program) := FrameShape d program.inputs program.outputs

abbrev Index := C.Scalar.DefinitionIndex readFunction

abbrev resolve := C.Floating.Ambient.resolveFormula

structure Certificate (source : Checked) (texts : List String) (name symbol : String) where
  proc : CheckedProc
  selected : source.findProc? name = some proc
  op : AmbientOp
  declared : proc.decl.nativeLeaf = some (.ambient op)
  program : IEEE.Ambient.Formula.Program
  operation : program? op = some program
  adapter : Function
  resolved : resolve texts symbol = some adapter
  shape : Signature proc.decl program
  guards : adapter.guards = program.kinds.map required
  body : adapter.program = program.normal

theorem Certificate.definition (h : Certificate p texts name symbol) :
    ∃ text ∈ texts, readFunction text = some h.adapter ∧ h.adapter.name = symbol :=
  C.Floating.Ambient.definition_of_resolve h.resolved

def inspect (p : Checked) (texts : List String) (name symbol : String)
    (index : Index texts := .prepare readFunction texts) : Result (Certificate p texts name symbol) :=
  match selected : p.findProc? name with
  | none => .error s!"{name}: missing ambient declaration"
  | some proc =>
    match declared : proc.decl.nativeLeaf with
    | some (.ambient op) =>
      match operation : program? op, got : index.get (·.name) symbol with
      | some plan, some a =>
        if ok : Signature proc.decl plan ∧ a.guards = plan.kinds.map required ∧ a.program = plan.normal then
          .ok ⟨proc, selected, op, declared, plan, operation, a, (index.first (·.name) symbol).symm.trans got,
            ok.1,ok.2.1,ok.2.2⟩
        else .error s!"{name}: mismatched ambient formula, mode, signature or guards"
      | _,_ => .error s!"{name}: unsupported ambient formula in '{symbol}'"
    | _ => .error s!"{name}: expected an ambient declaration"

end Vive.Core.Native.FloatingC.Ambient.Formula
