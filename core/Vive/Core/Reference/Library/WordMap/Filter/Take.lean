-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Extract
import Vive.Core.Reference.Library.WordMap.Remove.Close.Kernel
import Vive.Core.Reference.Library.Adapter.Structure

/-! The extraction worker must resume at the original bucket even
    if the chain repair finishes at a different vacancy. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Take
open Adapter
abbrev Held (K : Type) [KeyForm K] := {x : Cursor K // x.live}
variable {K : Type} [KeyForm K] [DecidableEq K]
def spec (v : Held K) : Call :=
  let x := v.val
  ⟨#[some x.ticket,none,none],x.mem,x.policy,x.t.width,true,
    #[none,some (x.take v.property).token,some x.item.key],x.mem⟩

inductive Mark where | mask | pos | left | hash | last deriving DecidableEq
inductive Store where | hole | repaired | key deriving DecidableEq
private abbrev Part := Payload Mark Store
private abbrev Frame := Structured Mark Store
private def num (m : Mark) : Part := .word (.ref m)
private def cursor (row : Store) : Part := .tuple [.atom row,num .mask,num .pos,num .left]
private def ticket : Part := .tuple [cursor .hole,num .hash,.atom .key]
private def before : Frame := #[ticket.symbol,.vacant,.vacant]
private def out : Frame := #[.vacant,(cursor .repaired).symbol,.object (.atom .key)]
private def frame (s : Store) (m : Mark) : Frame := #[.object (.atom s),.word (.ref .mask),.word (.ref m)]
private def env (v : Held K) : Env Mark Store :=
  let x := v.val
  {scalar
    | .mask => mask x.t.width | .pos => x.slot.toUInt64 | .left => x.left
    | .hash => x.item.hash | .last => x.repaired.hole.toUInt64
   object
    | .hole => x.hole.storage x.read | .repaired => x.repaired.table.storage x.read | .key => x.item.key
   memory _ := x.mem, policy:=x.policy, units:=x.t.width}
variable (K) in
private abbrev world := World.structured (env (K:=K))
private theorem meaning (v : Held K) : (Pattern.mk before true out 0).eval (world K v)=spec v := by
  simp only [spec,Cursor.resumes];rfl

private def close (c : Remove.Close.Certificate p q K) :
    Summary (world K) p (entry (world K) q (frame .hole .pos)) 0 :=
  ⟨true,frame .repaired .last,0,⟨1,20⟩,false,fun v => by
    let x := v.val
    have live : x.live := v.property
    have cut := Cursor.cutOK live
    have chain := Remove.startAt x.valid (Cursor.chosen live) cut.1 cut.2
    have run := c.repairs (read:=x.read) (m:=x.mem) (policy:=x.policy) chain
    have size : x.hole.width=x.t.width := Table.put_width ..
    have done : x.repaired.table.width=x.t.width := (Cursor.repairOK live).layout
    change Returns p x.policy (20*x.hole.width+1) (Machine.frame q (Remove.Close.args x.read x.hole x.slot))
      x.mem true (Remove.Close.result x.read x.repaired) x.mem at run
    simp only [Remove.Close.result,Remove.Close.args,size,done,Nat.add_comm (20*x.t.width)] at run
    exact run,by intro e;contradiction⟩

variable [Home.Select K] [DecidableEq Instr]
private def worker (p : Checked) : Summarize (world K) p := fun q f m => do
  if h : f=frame .hole .pos ∧ m=0 then
    return h.1 ▸ h.2 ▸ close (← Remove.Close.certify? p q)
  none
def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  let r : Reader (world K) p := {primitive:=structured? env,worker:=worker p}
  let c ← r.check q before out true
  return ⟨c.cost,fun v => by rw [←meaning v];exact c.executes v⟩
end Vive.Core.Reference.Library.WordMap.Filter.Take
