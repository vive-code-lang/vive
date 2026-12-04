-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.Core.Native.FloatingC.Block
import Vive.C.Views.Worker.Control
import Vive.C.Floating.Primitives

/-!
Match a floating-point calculation against its operand carriers, C expression and live continuations inside a byte-view worker.
-/

namespace Vive.Core.Native.ViewC.Numeric

open Vive.C.Views (Vars Worker)
open Vive.C.Floating (Fragment)
open Group (homes)

def inputType : ScalarInstr → Option IEEE.Precision
  | .convert p .. | .bits p _ | .neg p _ | .sqrt p _ | .binary p .. | .fma p .. => some p
  | _ => none

def outputType : ScalarInstr → Option Vive.C.Scalar.CType
  | .bits p _ => some (Vive.C.Floating.carrier p)
  | op => FloatingC.resultType op

abbrev carrier (vars : Vars) (i : Nat) := if Vive.C.Views.word32 vars i then Vive.C.Scalar.CType.u32 else Vive.C.Scalar.CType.u64

abbrev named (vars : Vars) (op : ScalarInstr) :=
  ∀ i ∈ op.inputs, ((homes vars).place i).isSome ∧ (inputType op).all (Vive.C.Floating.carrier · == carrier vars i)

abbrev refusal (f : Fragment) := (f.branch.map Prod.snd).getD f.next

abbrev matched (vars : Vars) (d : Nat) (op : ScalarInstr) (f : Fragment) :=
  op.floating ∧ named vars op ∧ Vive.C.Views.number? vars f.dst = some d ∧
    (Vive.C.Views.word32 vars d → outputType op = some .u32) ∧
    FloatingC.Match (homes vars) d op f.next (refusal f) f

abbrev links (w : Worker) (f : Fragment) (y n : Nat) :=
  Vive.C.Views.Control.Attached w f.next y ∧ (f.branch.isSome → Vive.C.Views.Control.Attached w (refusal f) n)

abbrev form? (w : Worker) (loc : String) := (w.fetch loc).bind Vive.C.Views.Numeric.form

def site (w : Worker) (loc : String) (d : Nat) (op : ScalarInstr) (y n : Nat) :=
  match form? w loc with
  | none => False
  | some f => matched w.vars d op f ∧ links w f y n

instance : Decidable (site w loc d op y n) := by unfold site; split <;> infer_instance

def sourceType (q : CheckedProc) (i : Nat) := (q.decl.slots[i]?.getD default).ty

abbrev transport (q : CheckedProc) (vars : Vars) (i d : Nat) (p : IEEE.Precision) (x z : Vive.C.Scalar.Place) :=
  sourceType q i = .fp p ∧ Vive.C.Views.number? vars x = some i ∧ Vive.C.Views.number? vars z = some d ∧
    (Vive.C.Views.word32 vars d → p = .binary32)

def readTransfer (q : CheckedProc) (vars : Vars) (i d : Nat) (x z : Vive.C.Scalar.Place) :
    Option (Σ p, PLift (transport q vars i d p x z)) :=
  match sourceType q i with
  | .fp p => if ok : transport q vars i d p x z then some ⟨p,⟨ok⟩⟩ else none
  | _ => none

/-- Primitive invocations whose results use the IEEE platform contract.
    Pure bit transfers and the checked word import do not invoke it. -/
def primitives (worker : Worker) :=
  worker.blocks.filterMap fun (_,b) => (Vive.C.Views.Numeric.form b).bind (·.rhs.primitive?)


end Vive.Core.Native.ViewC.Numeric
