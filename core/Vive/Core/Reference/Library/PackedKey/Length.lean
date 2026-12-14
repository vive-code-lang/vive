-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Query

namespace Vive.Core.Reference.Library.PackedKey.Length
open Machine

structure Input where
  key : Key
  policy : RunPolicy
  mem : Memory
def args (x : Input) (n : Option Value) := #[some (ContentKey.view x.key),n]
def spec (x : Input) : Adapter.Call :=
  ⟨args x none,x.mem,x.policy,0,true,args x (word x.key.size),x.mem⟩

private def code : List Instr := [.step (.scalar 1 (.project 0 ⟨true,[1]⟩)) 1 1,.ret true]
private theorem reports (c : Body q code 0) (x : Input) : (spec x).runs p q 2 := by
  let v := args x (word x.key.size)
  have read_ : runOp x.policy (args x none) x.mem (.scalar 1 (.project 0 ⟨true,[1]⟩))=.ok ⟨true,v,x.mem⟩ := rfl
  change Returns p x.policy 2 (frame q (args x none)) x.mem true v x.mem
  rw [frame,entry_vacant_locals c.vacant,Array.replicate_zero,Array.append_empty]
  exact ⟨v,(step (c.site 0) read_).trans (ret (c.site 1)),rfl⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← body? q code 0
  return ⟨⟨2,0⟩,reports c.down⟩

end Vive.Core.Reference.Library.PackedKey.Length
