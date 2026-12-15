-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Loop

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter

private theorem steps (r : Request) : scheme.invariant.potential (entered r)=2+r.work := by
  change r.count+1+(1+r.count)*((WordSet.Find.probe r.base).cut.before.length+1)=2+r.work
  rw [WordSet.Find.cut,Nat.mul_succ]
  change r.count+1+((1+r.count)*(WordSet.locate r.t r.base.key).before.length+(1+r.count))=
    2+(r.count+(r.count+(1+r.count)*(WordSet.locate r.t r.base.key).before.length))
  omega

def find? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation Request.spec p q) := do
  if v : VacantLocals q 8 then
    let c ← (checker p).certify? q
    return c.implementation v 2 fun x => by
      refine ⟨entered x,rfl,?_,rfl,(steps x).trans (Nat.add_comm ..)⟩
      unfold Request.spec; rw [←Cursor.start x]; rfl
  none

end Vive.Core.Reference.Library.PackedKey.Set
