-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Definitions
import Vive.Core.Reference.Ambient.Oracle
import Vive.Compiler.Correspondence.ProviderEquality

/-!
# Matching a declared ambient primitive to its emitted definition

The inspected adapter is the first function for the selected symbol
accepted by the ambient C reader. The witness retains both its text
and checked procedure. All live parameters remain live on either
exit, and only the success continuation receives the new result.
Validation checks the numerical operation and each parsed guard.
-/

namespace Vive.Core.Native.FloatingC.Ambient

open IEEE.Ambient
open Vive.C.Floating.Ambient
open Reference.Ambient (instruction? typeOf)

deriving instance DecidableEq for IEEE.Ambient.Instruction

abbrev modes (d : Proc) (s : Slot) := (s.ty, s.live, d.liveOnExit true s, d.liveOnExit false s)

def FrameShape (d : Proc) (ins outs : List Port) :=
  d.locals.isEmpty ∧ d.args.map (modes d) =
    ins.map (fun p => (typeOf p,true,true,true)) ++ outs.map (fun p => (typeOf p,false,true,false))

instance : Decidable (FrameShape d ins outs) := by unfold FrameShape; infer_instance

abbrev Signature (d : Proc) (instr : Instruction) := FrameShape d instr.inputs [instr.output]

abbrev Index := C.Scalar.DefinitionIndex readAdapter

abbrev resolve := C.Floating.Ambient.resolveSingle

structure Certificate (source : Checked) (texts : List String) (name symbol : String) where
  proc : CheckedProc
  selected : source.findProc? name = some proc
  op : AmbientOp
  declared : proc.decl.nativeLeaf = some (.ambient op)
  adapter : C.Floating.Ambient.Adapter
  resolved : resolve texts symbol = some adapter
  operation : instruction? op = some adapter.operation
  shape : Signature proc.decl adapter.operation
  checked : adapter.test = Test.required adapter.operation

theorem Certificate.definition (h : Certificate p texts name symbol) :
    ∃ text ∈ texts, readAdapter text = some h.adapter ∧ h.adapter.name = symbol :=
  definition_of_resolve h.resolved

def inspect (p : Checked) (texts : List String) (name symbol : String)
    (index : Index texts := .prepare readAdapter texts) : Result (Certificate p texts name symbol) :=
  match selected : p.findProc? name with
  | none => .error s!"{name}: missing ambient declaration"
  | some proc =>
    match declared : proc.decl.nativeLeaf with
    | some (.ambient op) =>
      match got : index.get (·.name) symbol with
      | none => .error s!"{name}: unsupported ambient C definition '{symbol}'"
      | some a =>
        if ok : instruction? op = some a.operation ∧ Signature proc.decl a.operation ∧
            a.test = Test.required a.operation then
          .ok ⟨proc, selected, op, declared, a, (index.first (·.name) symbol).symm.trans got, ok.1, ok.2.1, ok.2.2⟩
        else .error s!"{name}: mismatched ambient instruction, signature or guard"
    | _ => .error s!"{name}: expected an ambient declaration"

end Vive.Core.Native.FloatingC.Ambient
