-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Checked
import Vive.C.Scalar.Worker
namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

def layout (w : Worker) : Homes :=
  ⟨fun i => (w.vars[i]?).map Variable.place, fun _ => false⟩

def storage (ty : Ty) : Option CType :=
  ty.intDomain?.map fun d => .fixed d.rep

abbrev Signature (q : CheckedProc) (w : Worker) :=
  q.decl.args.map (storage ·.ty) = w.params.map (some ·.ty) ∧
  q.decl.locals.map (storage ·.ty) = w.locals.map (some ·.ty)

abbrev HasType (w : Worker) (i : Nat) (ty : CType) := (w.vars[i]?).map Variable.ty = some ty

def ArgType (w : Worker) (r : IntRep) : Arg → Prop
  | .lit n => intWord (r.decode n) = n
  | .reg i => HasType w i (.fixed r)

instance (w : Worker) (r : IntRep) (arg : Arg) : Decidable (ArgType w r arg) := by
  cases arg <;> unfold ArgType <;> infer_instance

abbrev ValidDomain (d : IntDomain) := d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

abbrev Types (w : Worker) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ (op.fn == .cast ∨ op.src = op.dst.rep) ∧
    HasType w dst (.fixed op.dst.rep) ∧ ArgType w op.src x ∧ ArgType w op.src y

end Vive.Core.Native.ScalarC.Workers
