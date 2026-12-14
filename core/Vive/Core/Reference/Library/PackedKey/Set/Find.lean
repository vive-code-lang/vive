-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Loop

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter

private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem steps (r : Request) : scheme.invariant.potential (entered r)=2+r.work := by
  change r.count+1+(1+r.count)*((WordSet.Find.probe r.base).cut.before.length+1)=2+r.work
  rw [WordSet.Find.cut,Nat.mul_succ]
  change r.count+1+((1+r.count)*(WordSet.locate r.t r.base.key).before.length+(1+r.count))=
    2+(r.count+(r.count+(1+r.count)*(WordSet.locate r.t r.base.key).before.length))
  omega

private theorem run_ (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 8) (r : Request) :
    r.spec.runs p q ((price c.rate).bound r.work) := by
  have h := c.runs (entered r)
  rw [steps,Nat.mul_add] at h
  unfold Call.runs Request.spec
  rw [←Cursor.start r]
  rw [Machine.frame,entry_vacant_locals vac]
  exact h

def find? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation Request.spec p q) := do
  if v : VacantLocals q 8 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run_ c v⟩
  none

end Vive.Core.Reference.Library.PackedKey.Set
