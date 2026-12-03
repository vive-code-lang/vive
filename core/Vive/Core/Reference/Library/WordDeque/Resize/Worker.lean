-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Scheme
import Vive.Core.Reference.Library.WordDeque.Resize.Tests
import Vive.Core.Reference.Library.WordDeque.Resize.Actions
import Vive.Core.Reference.Library.WordDeque.Resize.Calls

/-! Certify both selected loops. A resize can invoke the separately
    certified truncation worker on its shrinking path. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Resize
open Adapter

private def paths [DecidableEq Instr] (p : Checked) (k : Kind) (get : Truncate p) : Flow.Flexible (scheme k) p where
  all := Phase.all
  covers := Phase.covers
  reader t := {compare := compare k t,calculate := calculate k t,primitive := primitive k t,worker := worker p get k t}
  sound := sound k

private def make (k : Kind) (init : VacantLocals proc k.locals) (c : Flow.Proof (scheme k).invariant p proc) :
    Worker p proc k where
  cost := ⟨c.rate,c.rate⟩
  executes r := by
    let o := k.result r
    change Returns p r.policy (c.rate+c.rate*k.work r) (Machine.frame proc (k.args r r.deq)) r.mem o.ok (k.args r o.deq) o.mem
    rw [Machine.frame,entry_vacant_locals init,show c.rate+c.rate*k.work r=c.rate*(k.work r+1) by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]]
    have run := c.runs ⟨_,initial k r⟩
    cases k <;> exact run

private def verify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (k : Kind) (get : Truncate p) :
    Option (Worker p proc k) :=
  if h : VacantLocals proc k.locals then (Flow.Flexible.certify? (paths p k get) proc).map (make k h) else none

def raw? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (k : Kind) : Option (Worker p proc k) :=
  verify? p proc k fun q => verify? p q .cut fun _ => none

end Resize

end Vive.Core.Reference.Library.WordDeque
