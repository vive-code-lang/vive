-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Plain
import Vive.C.Scalar.Worker.Body
namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

/-- Lowering names the outer locals after their original slot number,
    and can omit an unobserved intermediate entirely. -/
def localIndex? (v : Variable) : Option Nat :=
  if v.name.startsWith "s" then (v.name.drop 1).toNat? else none

def binding (w : Worker B) (slot : Nat) : Option Variable :=
  w.params[slot]? <|> w.locals.find? (localIndex? · == some slot)

def layout (w : Worker) : Homes :=
  ⟨fun i => (binding w i).map Variable.place, fun _ => false⟩

def storage : Ty → Option CType
  | .boolean => some .boolean
  | ty => ty.intDomain?.map fun d => .fixed d.rep

abbrev Signature (q : CheckedProc) (w : Worker) :=
  q.decl.args.map (storage ·.ty) = w.params.map (some ·.ty) ∧
  ∀ v ∈ w.locals, (localIndex? v).any fun i => w.params.length ≤ i && i < q.decl.slots.length

abbrev HasType (w : Worker) (i : Nat) (ty : CType) := (binding w i).map Variable.ty = some ty

def ArgType (w : Worker) (r : IntRep) : Arg → Prop
  | .lit n => intWord (r.decode n) = n
  | .reg i => HasType w i (.fixed r)

instance (w : Worker) (r : IntRep) (arg : Arg) : Decidable (ArgType w r arg) := by
  cases arg <;> unfold ArgType <;> infer_instance

abbrev ValidDomain (d : IntDomain) := d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

abbrev Types (w : Worker) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ (op.fn == .cast ∨ op.src = op.dst.rep) ∧
    HasType w dst (.fixed op.dst.rep) ∧ ArgType w op.src x ∧ ArgType w op.src y

abbrev PlainTypes (w : Worker) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ Plain.Compatible op ∧ (op.fn.compares → op.dst = .word) ∧
    HasType w dst (Plain.resultType op) ∧ ArgType w op.src x ∧ ArgType w op.src y

end Vive.Core.Native.ScalarC.Workers
