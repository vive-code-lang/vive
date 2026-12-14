-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations
import Vive.Core.Reference.Library.Adapter.Cases

/-! Follow the selected equality adapter to the comparison of key contents. -/
namespace Vive.Core.Reference.Library.OwnerKey.Comparison
open Adapter ContentKey
variable {K : Type} [ContentKey K]
structure Input (K : Type) where
  left : K
  right : K
  policy : RunPolicy
  mem : Memory
def spec (x : Input K) : Call :=
  let answer := if same x.left x.right then 1 else 0
  ⟨#[some (view x.left),some (view x.right),none],x.mem,x.policy,units x.right,true,
    pair x.left x.right answer,x.mem⟩

private def env (x : Input K) : Env Unit Bool where
  scalar _ := if same x.left x.right then 1 else 0
  object right := if right then view x.right else view x.left
  policy := x.policy
  memory _ := x.mem
  units := units x.right
private def args (answer : Symbol Unit Bool) : Template Unit Bool := #[.object false,.object true,answer]
private def result := args (.word (.ref ()))

variable [Operations K]

private def calls [DecidableEq Instr] (p : Checked) : Summarize (env (K:=K)) p := fun q f m => do
  if h : f=args (.word (.lit 1)) then
    let c ← Operations.equal? (K:=K) p q
    return ⟨true,result,m,c.cost,false,fun x => by
      rw [h]
      exact c.run x.left x.right,by intro z;contradiction⟩
  none

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  let reader : Reader (env (K:=K)) p := {worker:=calls p}
  let c ← reader.check q (args .vacant) result true
  return ⟨c.cost,fun x => c.executes x⟩

end Vive.Core.Reference.Library.OwnerKey.Comparison
