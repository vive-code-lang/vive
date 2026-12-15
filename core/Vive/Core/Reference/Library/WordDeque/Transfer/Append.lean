-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Entry
import Vive.Core.Reference.Library.WordDeque.Transfer.Request
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader

namespace Vive.Core.Reference.Library.WordDeque.Transfer.Append
open Vive.Core Reference Library WordDeque
open scoped Loop

def code (q : CheckedProc) (reserve move : String) : List Instr :=
  let types := q.decl.params.map Ty.var
  [.step (.unpack 1 [2,3]) 1 1,
   .step (.slen 4 2) 2 2,
   .step (.call reserve types [0,4] []) 3 10,
   .step (.unpack 0 [5,6]) 4 4,
   .step (.slen 8 5) 5 5,
   .step (.bin .add 7 (.reg 6) (.reg 8)) 6 6,
   .step (.call move types [2,3,5,7,4] []) 7 7,
   .step (.pack 0 [5,6]) 8 8,
   .step (.pack 1 [2,3]) 9 9,
   .ret true,
   .step (.pack 1 [2,3]) 11 11,
   .ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  reserve : Library.Worker p (Reserve.Worker p · .reserve Value)
  move : Library.Worker p (Loop.Kernel p)
  body : Body q (code q reserve.name move.name) 7

variable (g : Kernel p q) (a : Append)
local notation "orig" => a.donor
local notation "dest" => a.space.deq
local notation "num" => word a.donor.len.toUInt64
local notation "size" => word a.space.deq.len.toUInt64
local notation "end_" => word (Nat.toUInt64 (a.space.deq.head+a.space.deq.len))
local notation "mem" => a.space.mem
def opened (v : Ring Value) (n : Option Value) : Slots :=
  #[some v.owner,none,some (orig).image.storage,word (orig).head.toUInt64,n,none,none,none,none]
def stage (s d : Ring Value) (pos len : Option Value) : Slots :=
  #[none,none,some s.image.storage,word s.head.toUInt64,num,some d.image.storage,word d.head.toUInt64,pos,len]
def moved := a.stage a.empty a.combined end_ size

include g in
private theorem publish (ok : a.space.ok) : Returns p a.policy 3 ⟨q,7,a.moved⟩ mem true a.output mem := by
  let dst : Slots := #[some a.combined.owner,none,some a.empty.image.storage,word a.empty.head.toUInt64,num,none,none,end_,size]
  let out : Slots := #[some a.combined.owner,some a.empty.owner,none,none,num,none,none,end_,size]
  have x : runOp a.policy a.moved mem (.pack 0 [5,6])=.ok ⟨true,dst,mem⟩ := rfl
  have y : runOp a.policy dst mem (.pack 1 [2,3])=.ok ⟨true,out,mem⟩ := rfl
  rw [output,if_pos ok]
  exact ⟨out,(step (g.body.site 7) x).trans ((step (g.body.site 8) y).trans (ret (g.body.site 9))),rfl⟩

include g in
private theorem successful (ok : a.space.ok) :
    Returns p a.policy (Loop.fuel (orig).len+7) ⟨q,3,a.opened dest num⟩ mem true a.output mem := by
  let stage := a.stage orig dest
  have unpack : runOp a.policy (a.opened dest num) mem (.unpack 0 [5,6])=.ok ⟨true,stage none none,mem⟩ := rfl
  have length : runOp a.policy (stage none none) mem (.slen 8 5)=.ok ⟨true,stage none size,mem⟩ := rfl
  have pos : runOp a.policy (stage none size) mem (.bin .add 7 (.reg 6) (.reg 8))=.ok ⟨true,stage end_ size,mem⟩ := by
    rw [show ((dest).head+(dest).len).toUInt64=(dest).head.toUInt64+(dest).len.toUInt64 by simp];rfl
  have sub := Loop.executes (pol:=a.policy) (m:=mem) g.move.cert (a.move ok)
  have send : ([2,3,5,7,4].map fun i => (stage end_ size)[i]!).toArray=(a.move ok).args := by rfl
  have ready : restoreArgs (stage end_ size) [2,3,5,7,4] (a.move ok).output=a.moved := by
    rw [Run.output,a.joined ok,a.rest ok];restoreDeque
  have call := g.move.call (g.body.site 6) send sub (Nat.le_refl _) ready (publish g a ok)
  exact call.before ((step (g.body.site 3) unpack).trans ((step (g.body.site 4) length).trans (step (g.body.site 5) pos)))

include g in
private theorem returned :
    Returns p a.policy (Loop.fuel (orig).len+7) ⟨q,if a.space.ok then 3 else 10,a.opened dest num⟩
      mem a.space.ok a.output mem := by
  cases ok : a.space.ok
  · simp only [Bool.false_eq_true,↓reduceIte,a.refused ok,output,ok]
    let f : Slots := #[some a.deq.owner,some (orig).owner,none,none,num,none,none,none,none]
    have pack : runOp a.policy (a.opened a.deq num) mem (.pack 1 [2,3])=.ok ⟨true,f,mem⟩ := rfl
    exact ⟨f,(step (g.body.site 10) pack).trans (ret (g.body.site 11)),rfl⟩
  · exact successful g a ok

def cost : Adapter.Cost := ⟨g.reserve.cert.cost.fixed+26,8⟩
include g in
theorem executes : a.spec.runs p q ((cost g).bound a.spec.units) := by
  let first := a.args ++ Array.replicate 7 none
  let after := a.opened a.deq num
  have unpack : runOp a.policy first a.mem (.unpack 1 [2,3])=.ok ⟨true,a.opened a.deq none,a.mem⟩ := rfl
  have len : runOp a.policy (a.opened a.deq none) a.mem (.slen 4 2)=.ok ⟨true,after,a.mem⟩ := rfl
  have sub := g.reserve.cert.executes a.need
  change Returns p a.policy (g.reserve.cert.cost.bound 0) (Machine.frame _ _) a.mem a.space.ok _ mem at sub
  have call := g.reserve.call (s:=after) (ready:=a.opened dest num) (g.body.site 2) rfl sub (Nat.le_refl _) (by restoreDeque) (returned g a)
  change Returns p a.policy _ (Machine.frame q a.args) a.mem a.space.ok a.output mem
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  have fuel : (cost g).bound a.spec.units=(g.reserve.cert.cost.bound 0+1+(Loop.fuel (orig).len+7))+2 := by
    simp only [cost,Adapter.Cost.bound,Loop.fuel,spec];omega
  rw [fuel]; exact call.before ((step (g.body.site 0) unpack).trans (step (g.body.site 1) len))

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let reserve ← Library.Worker.find? p q 2 (Reserve.worker? p · .reserve Value)
  let move ← Library.Worker.find? p q 6 (Loop.inspect? p)
  let g := Kernel.mk reserve move (←body? q (code q reserve.name move.name) 7).down
  return ⟨cost g,executes g⟩
end Vive.Core.Reference.Library.WordDeque.Transfer.Append
