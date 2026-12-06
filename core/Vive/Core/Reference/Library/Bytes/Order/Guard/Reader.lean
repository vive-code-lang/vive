-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Body

/-! The guard-style byte equality procedure consumes its result
    bit as the exit tag. Both arguments and memory survive either exit. -/
namespace Vive.Core.Reference.Library.Bytes.Order.Guard

def code : List Instr := [
  .step (.equalViews 2 0 1) 1 1,
  .step (.cmp .eq (.reg 2) (.lit 1)) 2 3,
  .ret true,.ret false]
def args (p : Pair) := #[view p.left,view p.right]
def work (p : Pair) (b : Option Value) := #[view p.left,view p.right,b]
def bit (b : Bool) := word (if b then 1 else 0)
structure Request where
  pair : Pair
  policy : RunPolicy
def spec (r : Request) : Adapter.Call :=
  let p := r.pair
  ⟨args p,p.memory,r.policy,0,same p,args p,p.memory⟩
private theorem checked (p : Pair) : runOp pol (work p none) p.memory (.equalViews 2 0 1) =
    .ok ⟨true,work p (bit (same p)),p.memory⟩ := by
  rw [runOp,result p rfl rfl]; rfl
private theorem ended (c : Body q code 1) (pair : Pair) (ok : Bool) :
    Returns p pol 2 ⟨q,1,work pair (bit ok)⟩ mem ok (args pair) mem := by
  have h : runOp pol (work pair (bit ok)) mem (.cmp .eq (.reg 2) (.lit 1)) =
      .ok ⟨ok,work pair (bit ok),mem⟩ := by cases ok <;> rfl
  have ret_ : Returns p pol 1 ⟨q,if ok then 2 else 3,work pair (bit ok)⟩ mem ok (args pair) mem := by
    cases ok
    · exact ⟨_,Library.ret (c.site 3),rfl⟩
    · exact ⟨_,Library.ret (c.site 2),rfl⟩
  exact ret_.before (Library.step (c.site 1) h)
def worker (c : Body q code 1) : Adapter.Implementation spec p q where
  cost := ⟨3,0⟩
  executes r := by
    let pair := r.pair
    have run_ := (ended (p:=p) (pol:=r.policy) (mem:=pair.memory) c pair (same pair)).before
      (Library.step (c.site 0) (checked pair))
    change Returns p _ 3 (Machine.frame q (args pair)) _ _ _ _
    rw [Machine.frame,entry_vacant_locals c.vacant]; exact run_
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :=
  (body? q code 1).map fun c => worker (p:=p) c.down

end Vive.Core.Reference.Library.Bytes.Order.Guard
