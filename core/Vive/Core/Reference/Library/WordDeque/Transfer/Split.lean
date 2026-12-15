-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Entry
import Vive.Core.Reference.Library.WordDeque.Transfer.Request
import Vive.Core.Reference.Library.WordDeque.Init.Worker

namespace Vive.Core.Reference.Library.WordDeque.Transfer.Split
open Vive.Core Reference Library WordDeque
open scoped Loop

def code (q : CheckedProc) (init move : String) : List Instr :=
  let types := q.decl.params.map Ty.var
  [.step (.unpack 0 [3,4]) 1 1,
   .step (.slen 5 3) 2 2,
   .step (.cmp .le (.reg 1) (.reg 5)) 3 11,
   .step (.bin .sub 6 (.reg 5) (.reg 1)) 4 4,
   .step (.call init types [2,6] []) 5 11,
   .step (.unpack 2 [7,8]) 6 6,
   .step (.bin .add 9 (.reg 4) (.reg 1)) 7 7,
   .step (.call move types [3,9,7,8,6] []) 8 8,
   .step (.pack 2 [7,8]) 9 9,
   .step (.pack 0 [3,4]) 10 10,
   .ret true,
   .step (.pack 0 [3,4]) 12 12,
   .ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  init : Library.Worker p (Init.Round.Certificate p)
  move : Library.Worker p (Loop.Kernel p)
  body : Body q (code q init.name move.name) 7

variable (g : Kernel p q) (r : Request Value)
local notation "len" => word r.deq.len.toUInt64
local notation "num" => word (Nat.toUInt64 (size r))
local notation "pos" => word (Nat.toUInt64 (r.deq.head+cut r))
local notation "new" => Init.Request.result (init r)
local notation "mem" => Init.Request.final (init r)
def opened (n k out : Option Value) : Slots :=
  #[none,word r.a,out,some r.deq.image.storage,word r.deq.head.toUInt64,n,k,none,none,none]
def stage (src dst : Ring Value) (i : Option Value) : Slots :=
  #[none,word r.a,none,some src.image.storage,word src.head.toUInt64,len,num,some dst.image.storage,word dst.head.toUInt64,i]
def moved (d : Ring) := stage r (before r) (suffix r d) pos

include g in
private theorem publish (d : Ring) : Returns p r.policy 3 ⟨q,8,moved r d⟩ mem true (output r (some d)) mem := by
  let b := before r
  let e := suffix r d
  let dst : Slots := #[none,word r.a,some e.owner,some b.image.storage,word b.head.toUInt64,len,num,none,none,pos]
  let out : Slots := #[some b.owner,word r.a,some e.owner,none,none,len,num,none,none,pos]
  have x : runOp r.policy (moved r d) mem (.pack 2 [7,8])=.ok ⟨true,dst,mem⟩ := rfl
  have y : runOp r.policy dst mem (.pack 0 [3,4])=.ok ⟨true,out,mem⟩ := rfl
  exact ⟨out,(step (g.body.site 8) x).trans ((step (g.body.site 9) y).trans (ret (g.body.site 10))),rfl⟩

private theorem send (ok : fits r) (h : new=some d) :
    ([3,9,7,8,6].map fun i => (stage r r.deq (fresh d) pos)[i]!).toArray=(move r ok h).args := by
  have z : (fresh d).len=0 := rfl
  simp only [Run.args,Run.slots,Run.end_,move,z,Nat.add_zero];rfl
private theorem receive (ok : fits r) (h : new=some d) :
    restoreArgs (stage r r.deq (fresh d) pos) [3,9,7,8,6] (move r ok h).output=moved r d := by
  have z : (fresh d).len=0 := rfl
  rw [Run.output,joined r ok h]
  simp only [Run.slots,Run.end_,move,z,Nat.add_zero];restoreDeque

include g in
theorem successful (ok : fits r) (h : new=some d) :
    Returns p r.policy (Loop.fuel (size r)+6) ⟨q,5,opened r len num (some d.owner)⟩ mem true (output r (some d)) mem := by
  let f := stage r r.deq (fresh d)
  have unpack : runOp r.policy (opened r len num (some d.owner)) mem (.unpack 2 [7,8])=.ok ⟨true,f none,mem⟩ := by
    rw [←fresh_owner r h]; rfl
  have at_ : runOp r.policy (f none) mem (.bin .add 9 (.reg 4) (.reg 1))=.ok ⟨true,f pos,mem⟩ := by
    rw [show (r.deq.head+cut r).toUInt64=r.deq.head.toUInt64+r.a by simp [cut]];rfl
  have sub := Loop.executes (pol:=r.policy) (m:=mem) g.move.cert (move r ok h)
  have call := g.move.call (g.body.site 7) (send r ok h) sub (Nat.le_refl _) (receive r ok h) (publish g r d)
  exact call.before ((step (g.body.site 5) unpack).trans (step (g.body.site 6) at_))

include g in
theorem refused (k : Option Value) :
    Returns p r.policy 2 ⟨q,11,opened r len k none⟩ m false (args r) m := by
  let f : Slots := #[some r.deq.owner,word r.a,none,none,none,len,k,none,none,none]
  have pack : runOp r.policy (opened r len k none) m (.pack 0 [3,4])=.ok ⟨true,f,m⟩ := rfl
  exact ⟨f,(step (g.body.site 11) pack).trans (ret (g.body.site 12)),rfl⟩

include g in
private theorem created (ok : fits r) :
    Returns p r.policy (Loop.fuel (size r)+6) ⟨q,if (new).isSome then 5 else 11,opened r len num ((new).map Ring.owner)⟩
      mem (new).isSome (output r new) mem := by
  cases h : new
  · exact (refused g r _).extend (by omega)
  · exact successful g r ok h

def budget := g.init.cert.proof.rate*65
include g in
private theorem allocate (ok : fits r) :
    Returns p r.policy (budget g+Loop.fuel (size r)+8) ⟨q,3,opened r len none none⟩
      r.mem (new).isSome (output r new) mem := by
  let f := opened r len num none
  let after := opened r len num ((new).map Ring.owner)
  have sub : r.deq.len.toUInt64-r.a=(size r).toUInt64 := by
    simpa [size,cut] using word_sub ok
  have calc_ : runOp r.policy (opened r len none none) r.mem (.bin .sub 6 (.reg 5) (.reg 1))=.ok ⟨true,f,r.mem⟩ := by
    unfold f;rw [←sub];rfl
  have resume : restoreArgs f [2,6] (Init.Round.output (init r))=after := by restoreDeque
  have call := g.init.call (s:=f) (g.body.site 4) rfl (g.init.cert.creates (init r)) (Nat.le_refl _) resume (created g r ok)
  rw [show budget g+Loop.fuel (size r)+8=(budget g+1+(Loop.fuel (size r)+6))+1 by omega]
  exact call.before (step (g.body.site 3) calc_)

def cost : Adapter.Cost := ⟨27+budget g,8⟩
include g in
theorem executes : (spec r).runs p q ((cost g).bound (spec r).units) := by
  let f := args r ++ Array.replicate 7 none
  let empty := opened r none none none
  let checked := opened r len none none
  have unpack : runOp r.policy f r.mem (.unpack 0 [3,4])=.ok ⟨true,empty,r.mem⟩ := rfl
  have measure : runOp r.policy empty r.mem (.slen 5 3)=.ok ⟨true,checked,r.mem⟩ := rfl
  have test : runOp r.policy checked r.mem (.cmp .le (.reg 1) (.reg 5))=.ok ⟨decide (fits r),checked,r.mem⟩ := by
    have eq : IR.Cmp.le.eval r.a r.deq.len.toUInt64 = decide (fits r) := by
      simpa [fits,cut] using cmp_le r.a.toNat_lt r.valid.length
    rw [←eq];rfl
  have path (n) : run p r.policy q r.mem (n+3) 0 f = run p r.policy q r.mem n (if fits r then 3 else 11) checked := by
    have eq := (step (g.body.site 0) unpack).trans ((step (g.body.site 1) measure).trans (step (p:=p) (n:=n) (g.body.site 2) test))
    simpa only [decide_eq_true_eq] using eq
  by_cases ok : fits r
  · simp only [spec,if_pos ok,Adapter.Call.runs,Machine.frame,entry_vacant_locals g.body.vacant]
    have go := path (budget g+Loop.fuel (size r)+8)
    rw [if_pos ok] at go
    exact ((allocate g r ok).before go).extend (by simp only [cost,Adapter.Cost.bound,Loop.fuel];omega)
  · simp only [spec,if_neg ok,Adapter.Call.runs,Machine.frame,entry_vacant_locals g.body.vacant]
    have no := path 2
    rw [if_neg ok] at no
    exact ((refused g r _).before no).extend (by simp only [cost,Adapter.Cost.bound];omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let create ← Library.Worker.find? p q 4 (Init.Round.certify? p)
  let move ← Library.Worker.find? p q 7 (Loop.inspect? p)
  let g := Kernel.mk create move (←body? q (code q create.name move.name) 7).down
  return ⟨cost g,executes g⟩

end Vive.Core.Reference.Library.WordDeque.Transfer.Split
