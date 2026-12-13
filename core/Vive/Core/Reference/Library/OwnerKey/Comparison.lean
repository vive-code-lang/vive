-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.Adapter.Cases

/-! Follow the selected equality adapter to the comparison of owner contents. -/
namespace Vive.Core.Reference.Library.OwnerKey.Comparison
open Adapter
structure Input where
  left : Key
  right : Key
  policy : RunPolicy
  mem : Memory
def spec (x : Input) : Call :=
  let answer := if x.left.same x.right then 1 else 0
  ⟨#[some x.left.view,some x.right.view,none],x.mem,x.policy,x.right.cells.size,true,
    Equal.args x.left x.right answer,x.mem⟩

private def env (x : Input) : Env Unit Bool where
  scalar _ := if x.left.same x.right then 1 else 0
  object right := if right then x.right.view else x.left.view
  policy := x.policy
  memory _ := x.mem
  units := x.right.cells.size
private def args (answer : Symbol Unit Bool) : Template Unit Bool := #[.object false,.object true,answer]
private def result := args (.word (.ref ()))

private def calls [DecidableEq Instr] (p : Checked) : Summarize env p := fun q f m => do
  if h : f=args (.word (.lit 1)) then
    let c ← Equal.certify? q
    return ⟨true,result,m,⟨7,6⟩,false,fun x => by
      rw [h]
      change Returns _ _ (7+6*x.right.cells.size) _ _ _ _ _
      rw [Nat.add_comm 7]
      exact Equal.Certificate.compares c.down x.left x.right 1,by intro z;contradiction⟩
  none

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) := do
  let reader : Reader env p := {worker:=calls p}
  let c ← reader.check q (args .vacant) result true
  return ⟨c.cost,fun x => c.executes x⟩

end Vive.Core.Reference.Library.OwnerKey.Comparison
