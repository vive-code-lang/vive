-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Discard.Body

/-! Discarding every pair is linear in the unvisited width plus the
    live count. Each successful next advances the cursor and removes
    one pair. The empty step releases precisely the held backing. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

namespace Discard
open Machine Adapter
variable {k : Kind} {cur : Cursor}

def units (c : Cursor) := c.width-c.pos+c.len
def Certificate.cost (d : Certificate p q k) : Cost :=
  ⟨d.take.cert.cost.fixed+d.last.cert.cost.fixed+4,max d.take.cert.cost.rate (d.take.cert.cost.fixed+4)⟩

private theorem charge (d : Certificate p q k) (v : cur.Ready) (e : cur.head = some x) :
    d.take.cert.cost.bound cur.skip+1+(d.cost.bound (units cur.rest)+3) ≤ d.cost.bound (units cur) := by
  have travel := v.circuit e
  have count := v.count e
  have sustain : units cur = units cur.rest + cur.skip + 2 := by unfold units; omega
  have skip_ : d.take.cert.cost.rate * cur.skip ≤ d.cost.rate * cur.skip :=
    Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have next_ : d.take.cert.cost.fixed + 4 ≤ d.cost.rate := Nat.le_max_right ..
  simp only [Cost.bound,sustain,Nat.mul_add]
  omega

private theorem loop (d : Certificate p q k) (v : cur.Ready) (len : cur.len = n) :
    Returns p policy (d.cost.bound (units cur)) ⟨q,0,start k cur⟩ m true out (cur.table.disposed m) := by
  induction n generalizing cur with
  | zero =>
    have none_ := cur.empty.mpr len
    let budget := d.last.cert.cost.fixed + 3
    have rest : Returns p policy budget ⟨q,if cur.head.isSome then 1 else 4,ready k cur⟩ m true out (cur.table.disposed m) := by
      rw [none_]
      exact finish d v none_
    have run_ := pull d v rest
    exact run_.extend (by rw [Cursor.skip_none none_]; unfold Cost.bound Certificate.cost budget; dsimp only; omega)
  | succ n ih =>
    cases head_ : cur.head with
    | none => have := cur.empty.mp head_; omega
    | some x =>
      let budget := d.cost.bound (units cur.rest)
      have dec := v.count head_
      have run_ := ih v.next (show cur.rest.len = n by omega)
      have same : cur.rest.table.disposed m = cur.table.disposed m := by
        unfold Table.disposed
        rw [show cur.rest.table.width = cur.table.width from cur.rest_width]
      rw [same] at run_
      have rest : Returns p policy (budget+3) ⟨q,if cur.head.isSome then 1 else 4,ready k cur⟩ m true out (cur.table.disposed m) := by
        rw [head_]
        exact run_.before (skip d head_)
      exact (pull d v rest).extend (charge d v head_)

theorem Certificate.disposes (d : Certificate p q k) (v : cur.Ready) :
    Returns p policy (d.cost.bound (units cur)) (frame q (args k cur)) m true out (cur.table.disposed m) := by
  rw [setup d]
  exact loop d v rfl

end Discard

end Iteration

end Vive.Core.Reference.Library.WordMap
