-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.IndexedRows
import Vive.Core.Optimize.Elision.Flow

namespace Vive.Core.IndexedRows
open Optimizer Optimizer.Elision

def Need.condition (limit : Arg) (n : Need) : Form :=
  let size := match n.capacity with
    | .bytes i => Form.term (.size i)
    | .word x => .arg x
  size.plus (.arg limit) (-(n.stride : Int))

def Plan.scope (r : Plan) (s : Loops.Spine p) : Scope :=
  ⟨s.head,r.needs.map (Need.condition s.limit),(Std.HashSet.ofList (s.head :: s.body)).contains⟩

def predicate : Instr → Option Form
  | .step (.cmp .lt i j) .. => some (Rule.order i j 1).before
  | .step (.cmp .le i j) .. => some (Rule.order i j 0).before
  | _ => none

/-- The row preflight is only a proposal. Every load and removed
    comparison must follow from the gate on the actual loop edges. -/
def Plan.Checked (r : Plan) (s : Loops.Spine p) : Prop :=
  ∃ c : Certificate p .opaque (r.scope s),
    (r.reads.all fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)) ∧
    (r.tests.all fun pc => (p.code[pc]?.bind predicate).any (c.rows.getD pc []).entails)

def Plan.verify (r : Plan) (s : Loops.Spine p) : Option (PLift (r.Checked s)) := do
  let hints := Std.HashMap.ofList [(s.head,(r.needs.map (·.stride)).eraseDups)]
  let c ← establish p .opaque (r.scope s) hints (r.reads ++ r.tests).toArray
    (fun ins => ((Access.atInstr ins).map Form.fits).orElse fun _ => predicate ins)
  if ok : (r.reads.all fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)) ∧
      (r.tests.all fun pc => (p.code[pc]?.bind predicate).any (c.rows.getD pc []).entails) then
    return ⟨c,ok⟩
  none

end Vive.Core.IndexedRows
