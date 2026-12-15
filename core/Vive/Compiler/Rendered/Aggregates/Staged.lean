-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Staged
import Vive.Compiler.Rendered.Aggregates.Worker
import Vive.Core.Native.ScalarC.Export

/-! Relate the public preflight and staging to the complete worker
group in this export and the original source signature. -/
namespace Vive.Compiler.Rendered.Aggregates.Staged
open Core Native.MappedC Native.MappedC.Bodies
open C.Mapped.Body.Public (Adapter)

def scalar : C.Scalar.CType → Logical
  | .boolean => .flag
  | .fixed r => .integer (.full r)
  | _ => .word

def carrier (v : C.Scalar.Variable) := scalar v.ty

def accepts (ty : Ty) : C.Scalar.CType → Bool
  | .boolean => ty == .boolean
  | .fixed r => ty.intDomain?.any (fun d => d.rep == r && (d == .octet) == (IntDomain.full r == .octet))
  | _ => false

def bounds (d : Proc) := d.args.zipIdx.filterMap fun (slot,i) =>
  if slot.live then slot.ty.intDomain?.map (·,i) else none

def InputFrame (d : Proc) (vs : List C.Scalar.Variable) (n k : Nat) :=
  d.args.length = n+k ∧ ∀ x ∈ d.args.zipIdx, x.1.live = decide (x.2 < n) ∧ x.1.hostEdit = false ∧
    (x.1.live → vs[x.2]?.any (fun p => accepts x.1.ty p.ty))

instance : Decidable (InputFrame d vs n k) := by unfold InputFrame; infer_instance

abbrev Domains := List (IntDomain × Nat)

def Declared (vs : List C.Scalar.Variable) (rows : Domains) :=
  ∀ row ∈ rows, vs[row.2]?.map C.Scalar.Variable.ty = some (.fixed row.1.rep) ∧
    Native.ScalarC.Workers.ValidDomain row.1

instance : Decidable (Declared vs rows) := by unfold Declared; infer_instance

def tests (rows : Domains) := rows.flatMap (fun (d,i) => Native.ScalarC.tests i d)

def Signature (d : Proc) (a : Adapter) (output : Logical) :=
  d.args[a.inputs.length]?.bind (logical ∘ (·.ty)) = some output ∧
  Declared a.inputs (bounds d) ∧ a.checks = tests (bounds d)

instance : Decidable (Signature d a output) := by unfold Signature; infer_instance

def Form (w : Context) (a : Adapter) (output : Logical) :=
  a.calls w.worker ∧ w.proc.decl.args.length = a.inputs.length+1 ∧
  (∀ p ∈ inputs w.proc, a.inputs[p.1]?.map carrier = some p.2) ∧ (a.inputs.length,output) ∈ results w.proc true

instance : Decidable (Form w a output) := by unfold Form; infer_instance

structure Call (src low : Checked) (name : String) (u : C.Export) (test : C.Scalar.StatusTest := .nonzero) where
  adapter : Adapter
  parsed : u.unit.definitions.getLast?.bind C.Mapped.Body.Public.parse = some adapter
  named : adapter.name = u.symbol
  status : adapter.status = test
  worker : Worker src low name adapter.target u.unit test
  result : Logical
  inputs : InputFrame worker.declaration adapter.inputs adapter.inputs.length 1
  signature : Signature worker.declaration adapter result
  form : Form worker.context adapter result

def read (src low : Checked) (name : String) (u : C.Export) (choices : List Optimization.Worker := []) :
    Result ((test : C.Scalar.StatusTest) × Call src low name u test) := do
  match parsed : u.unit.definitions.getLast?.bind C.Mapped.Body.Public.parse with
  | none => throw "expected a public adapter with one staged result"
  | some a =>
    let w ← Worker.read src low name a.target u.unit choices a.status
    let d := w.declaration
    let some t := d.args[a.inputs.length]?.bind (logical ∘ (·.ty)) | throw "unsupported public result"
    if h : a.name = u.symbol ∧ InputFrame d a.inputs a.inputs.length 1 ∧ Signature d a t ∧ Form w.context a t then
      return ⟨a.status,a,parsed,h.1,rfl,w,t,h.2.1,h.2.2.1,h.2.2.2⟩
    throw "public staging, domains or worker signature differ"

end Vive.Compiler.Rendered.Aggregates.Staged
