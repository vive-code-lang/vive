-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Floating.Ambient.Primitive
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

def Signature (d : Proc) (instr : Instruction) :=
  d.locals.isEmpty ∧ d.args.map (modes d) =
    instr.inputs.map (fun p => (typeOf p,true,true,true)) ++ [(typeOf instr.output,false,true,false)]

instance : Decidable (Signature d instr) := by unfold Signature; infer_instance

abbrev Index := C.Scalar.DefinitionIndex readAdapter

def resolve (texts : List String) (symbol : String) :=
  texts.findSome? fun text => (readAdapter text).filter (·.name == symbol)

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
    ∃ text ∈ texts, readAdapter text = some h.adapter ∧ h.adapter.name = symbol := by
  let index := C.Scalar.DefinitionIndex.prepare readAdapter texts
  have found : index.get (·.name) symbol = some h.adapter := (index.first (·.name) symbol).trans h.resolved
  obtain ⟨row, found, eq⟩ := Option.map_eq_some'.mp found
  have present := index.selected found
  rw [eq] at present
  exact ⟨row.1,present⟩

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
