-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Restore
import Vive.C.Scalar.Effects.Writes
import Vive.C.Views.Worker.Variables
import Vive.Core.IR.Integer

namespace Vive.C.Views.Scoped
open Core (intWord IntRep)
def layout (v : Variable) : Option IntRep :=
  match v.mode.kind with
  | .word => some (if v.word32 then ⟨false,.u32⟩ else ⟨false,.u64⟩)
  | .fixed ⟨signed,.u64⟩ => if v.word32 then none else some ⟨signed,.u64⟩
  | _ => none

def address (vars : Vars) (p : Scalar.Place) := (index? vars p).getD vars.length

def project (vars : Vars) (s : Slots) : Scalar.Store := fun i => do
  let rep ← vars[i]?.bind layout
  return ⟨.fixed rep,(readWord s i).map rep.decode,true⟩

abbrev number (n : Int) := Value.word (intWord n)

structure Body where
  code : Scalar.Fragment
  dst : Scalar.Place
  refusal : String
  deriving Repr,DecidableEq

/-- The last assignment publishes the result. All tests leave through
    the same refusal edge. The integer reader checks the whole body. -/
def read (f : Scalar.Fragment) : Option Body := do
  let .assign (.outer p) _ ← f.body.getLast? | none
  let bad::more := f.body.filterMap Scalar.Effects.destination | none
  guard (more.all (· == bad))
  return ⟨f,p,bad⟩

def fragment (f : Scalar.Fragment) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let out ← f.exec (address vars) (project vars s)
  return (out.label,Scalar.restore number s out.store)

end Vive.C.Views.Scoped
