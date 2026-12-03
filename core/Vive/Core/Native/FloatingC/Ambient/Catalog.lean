-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Formula.Reader

/-!
# The binding of a C numeric handler to a Core leaf

The C-side definition indexes preserve the first match for the
worker symbol. A successful binding exposes the selected source
procedure, declared operation, and resolved C handler. Parameters
and both exits agree with the declared input and result carriers.
-/

namespace Vive.Core.Native.FloatingC.Ambient

inductive Leaf (p : Checked) (ts : List String) (n sym : String) where
  | single (c : Certificate p ts n sym)
  | formulas (absent : resolve ts sym = none) (c : Formula.Certificate p ts n sym)

namespace Leaf

variable (c : Leaf p ts n sym)

def proc : Leaf p ts n sym → CheckedProc
  | .single a => a.proc
  | .formulas _ f => f.proc

def op : Leaf p ts n sym → AmbientOp
  | .single a => a.op
  | .formulas _ f => f.op

def handler : Leaf p ts n sym → C.Floating.Ambient.Handler
  | .single a => .single a.adapter
  | .formulas _ f => .formulas f.adapter

theorem resolved : C.Floating.Ambient.resolve ts sym = some c.handler := by
  unfold C.Floating.Ambient.resolve
  cases c with
  | single a =>
    have h : C.Floating.Ambient.resolveSingle ts sym = some a.adapter := a.resolved
    simp [h,handler]
  | formulas no f =>
    have absent : C.Floating.Ambient.resolveSingle ts sym = none := no
    have h : C.Floating.Ambient.resolveFormula ts sym = some f.adapter := f.resolved
    simp [absent,h,handler]

theorem selected : p.findProc? n = some c.proc := by
  cases c with
  | single a => exact a.selected
  | formulas _ a => exact a.selected

theorem declared : c.proc.decl.nativeLeaf = some (.ambient c.op) := by
  cases c with
  | single a => exact a.declared
  | formulas _ a => exact a.declared

theorem shape : FrameShape c.proc.decl c.handler.inputs c.handler.outputs := by
  cases c with
  | single a => exact a.shape
  | formulas _ a =>
    change FrameShape _ a.adapter.program.inputs a.adapter.program.outputs
    rw [a.body]
    exact a.shape

end Leaf

structure Tables (ts : List String) where
  singles : C.Scalar.DefinitionIndex C.Floating.Ambient.readAdapter ts
  formulas : Formula.Index ts

def Tables.prepare (ts : List String) : Tables ts :=
  ⟨.prepare _ ts,.prepare _ ts⟩

def Tables.resolve (t : Tables ts) (sym : String) : Option C.Floating.Ambient.Handler :=
  (t.singles.get (·.name) sym).map .single <|> (t.formulas.get (·.name) sym).map .formulas

theorem Tables.spec (t : Tables ts) (sym : String) : C.Floating.Ambient.resolve ts sym = t.resolve sym := by
  simp only [Tables.resolve,t.singles.first,t.formulas.first]
  rfl

def Tables.lookup (t : Tables ts) (p : Checked) (n sym : String) : Result (Leaf p ts n sym) :=
  match no : t.singles.get (·.name) sym with
  | none => do
    let c ← Formula.inspect p ts n sym t.formulas
    return .formulas ((t.singles.first (·.name) sym).symm.trans no) c
  | some _ => (inspect p ts n sym t.singles).map Leaf.single

def lookup (p : Checked) (ts : List String) := (Tables.prepare ts).lookup p

end Vive.Core.Native.FloatingC.Ambient
