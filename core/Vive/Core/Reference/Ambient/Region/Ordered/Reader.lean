-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Ordered.Plan
import Vive.Core.Reference.Ambient.Region.Matrix.Reader

/-!
Validate the reference postlude at its actual instruction positions and connect its call to the ordered provider selected in the row loop.
-/

namespace Vive.Core.Reference.Ambient.Region.Ordered

variable [DecidableEq Op] [DecidableEq IEEE.Ambient.Formula.Program]

def certify (t : Tail) (d : Matrix.Map) (p : Checked) (q : CheckedProc) : Option (Code t d p q) := do
  let prefix_ ← Matrix.rows? d p q
  let inner := t.plan d
  let walk := Region.route inner q
  let ⟨entry,start⟩ ← walk (t.start d) prefix_.no inner.intro [.init]
  let branch ← Matrix.site q entry inner.test
  let ⟨place,inputs⟩ ← walk inner.request branch.yes (t.start d) (t.loads d)
  let ⟨call,located⟩ ← serviceCall inner p q place
  let ⟨addr,wire⟩ ← walk (t.wires d) call.cont (t.values d) [.resultBits t.output]
  let put ← Matrix.site q addr (t.store d)
  let ⟨back,cycle⟩ ← walk (t.start d .advance) put.yes (t.values d) (t.drop d)
  let ⟨last,done⟩ ← walk d.done branch.no (t.start d) [.alias 4 2 false]
  if ok : call.key = prefix_.cycle.key ∧ ordered prefix_.cycle.op ∧ d.inner.next ≠ d.inner.accumulator ∧ back = entry then
    match fetch : q.code[last]? with
    | some (.ret true) =>
      return ⟨prefix_,call,ok.1,ok.2.1,ok.2.2.1,entry,branch.yes,branch.no,addr,put.yes,put.no,last,
        start,branch.hit,located.symm ▸ inputs,wire,put.hit,ok.2.2.2 ▸ cycle,done,fetch⟩
    | _ => none
  else none

end Vive.Core.Reference.Ambient.Region.Ordered
