-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Layout

/-! Scalar C instructions that produce and consume a logical boolean. -/
namespace Vive.Core.Native.ScalarC.Boolean
open Vive.C.Scalar

def value (b : Bool) : Int := if b then 1 else 0

def supported : ScalarInstr → Bool
  | .boolSet .. | .boolXor .. | .wordOfBool .. => true
  | _ => false

inductive Form (get : Nat → Option Place) : ScalarInstr → Expr → CType → Prop where
  | literal (b : Bool) : Form get (.boolSet b) (.literal .int (value b)) .boolean
  | xor (left : get i = some p) (right : get j = some q) :
    Form get (.boolXor i j) (.binary .ne (.load (.outer p)) (.load (.outer q))) .boolean
  | widen (bound : get i = some p) : Form get (.wordOfBool i) (.cast .u64 (.load (.outer p))) .u64

structure Expression (get : Nat → Option Place) (instr : ScalarInstr) where
  rhs : Expr
  type : CType
  proof : Form get instr rhs type

def expression? (get : Nat → Option Place) : (op : ScalarInstr) → Option (Expression get op)
  | .boolSet b => some ⟨_,_,.literal b⟩
  | .boolXor i j =>
    match a : get i, b : get j with
    | some _, some _ => some ⟨_,_,.xor a b⟩
    | _, _ => none
  | .wordOfBool i =>
    match a : get i with
    | some _ => some ⟨_,_,.widen a⟩
    | none => none
  | _ => none

/-- Every source consumed by a boolean operation names a boolean C object. -/
def sourceAt (vars : Nat → Option Variable) (i : Nat) : Option Place := do
  let v ← vars i
  guard (v.ty == .boolean)
  return v.place

abbrev source (w : Worker) := sourceAt (Workers.binding w)

inductive Rule (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | assign (expr : Form (source w) op rhs ty) (target : Workers.binding w dst = some v)
      (store : v.ty = ty) (success : yes ∈ pcs) :
      Rule w pcs (.step (.scalar dst op) yes no) (.transfer (Plain.block v.place rhs (C.label yes)))

def check? {w : Worker} (vars : Workers.Bindings w) (pcs : List Nat) [DecidablePred (· ∈ pcs)]
    (i : Instr) (b : Block) : Option (PLift (Rule w pcs i b)) :=
  match i,b with
  | .step (.scalar dst op) yes _, .transfer f => do
    let ⟨rhs,ty,expr⟩ ← expression? (sourceAt vars.val) op
    let ⟨v,target⟩ ← vars.read dst
    if ok : v.ty = ty ∧ yes ∈ pcs ∧ Plain.block v.place rhs (C.label yes) = f then
      some ⟨ok.2.2 ▸ Rule.assign (by simpa only [source,vars.property] using expr) target ok.1 ok.2.1⟩
    else none
  | _, _ => none

end Vive.Core.Native.ScalarC.Boolean
