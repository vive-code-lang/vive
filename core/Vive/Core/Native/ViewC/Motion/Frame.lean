-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import Vive.Core.IR.Program

/-! Bind the entry requirements to the supplied word parameters
    of the source declaration. Check the remaining memo equations
    on the entire control graph read from the C definition. -/
namespace Vive.Core.Native.ViewC.Motion
open C.Views.Motion (Plan)
open C.Views (Worker)
open C.Scalar (Place)

abbrev supplied (q : CheckedProc) (w : Worker) (p : Place) :=
  C.Views.Motion.ordinary w.vars p ∧ (q.decl.args[C.Views.Motion.address w.vars p]?).any (fun slot => slot.live && slot.ty == .word)

abbrev Initial (q : CheckedProc) (w : Worker) (s : Plan) := (s.need w.entry).saved = [] ∧
  ∀ p ∈ (s.need w.entry).inputs, supplied q w p

structure Frame (q : CheckedProc) (w : Worker) where
  plan : Plan
  initial : Initial q w plan
  accepted : C.Views.Motion.Valid plan w

def frame (q : CheckedProc) (w : Worker) : Result (Frame q w) := do
  if no : ¬C.Views.Motion.uses w then
    return ⟨C.Views.Motion.empty,by simp [Initial,C.Views.Motion.empty],C.Views.Motion.unused w no⟩
  let s := C.Views.Motion.propose w
  if ok : Initial q w s then
    return ⟨s,ok,(← C.Views.Motion.certify s w).down⟩
  throw s!"{q.decl.name}: unavailable initial motion input"

end Vive.Core.Native.ViewC.Motion
