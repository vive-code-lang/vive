-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.WordDeque.Storage
import Vive.Core.Reference.Library.Body

/-! Size queries and empty release on rings of arbitrary residents. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer
open Vive.Core Reference Library WordDeque

private def fixedCost : Adapter.Cost := ⟨4,0⟩

namespace Metric

def value (capacity : Bool) (r : Request Value) :=
  (if capacity then r.deq.cap else r.deq.len).toUInt64
def args (r : Request Value) : Slots := #[some r.deq.view,none]
def out (capacity : Bool) (r : Request Value) : Slots :=
  #[some r.deq.view,word (value capacity r)]
def spec (capacity : Bool) (r : Request Value) : Adapter.Call :=
  ⟨args r,r.mem,r.policy,0,true,out capacity r,r.mem⟩

private def measure (capacity : Bool) : Op :=
  if capacity then .scap 1 2 else .slen 1 2
private def code (capacity : Bool) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1, .step (measure capacity) 2 2,
   .step (.drop 2) 3 3, .ret true]

private theorem executes (b : Body q (code capacity) 1) (r : Request Value) :
    (spec capacity r).runs p q (fixedCost.bound (spec capacity r).units) := by
  change Returns p r.policy 4 (Machine.frame q (args r)) r.mem true (out capacity r) r.mem
  rw [Machine.frame,entry_vacant_locals b.vacant]
  let begin_ := args r ++ Array.replicate 1 none
  let ref : Slots := #[some r.deq.view,none,some (.reference r.deq.image.storage)]
  let seen := ref.set! 1 (word (value capacity r))
  let done := seen.set! 2 none
  have borrow : runOp r.policy begin_ r.mem (.borrow 2 0 ⟨true,[0]⟩)=.ok ⟨true,ref,r.mem⟩ := rfl
  have held : Image.Holds ref 2 r.deq.image := .inr rfl
  have read : runOp r.policy ref r.mem (measure capacity)=.ok ⟨true,seen,r.mem⟩ := by
    cases capacity
    · exact held.length
    · exact held.capacity
  have drop : runOp r.policy seen r.mem (.drop 2)=.ok ⟨true,done,r.mem⟩ := by
    change Except.ok (Effect.mk true done (Reference.release (.reference _) r.mem)) = _
    rw [Reference.release]
  exact ⟨done,(step (b.site 0) borrow).trans ((step (b.site 1) read).trans
    ((step (b.site 2) drop).trans (ret (b.site 3)))),rfl⟩

def read? [DecidableEq Instr] (capacity : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (spec capacity) p q) := do
  return ⟨fixedCost,executes (←body? q (code capacity) 1).down⟩

end Metric

namespace Empty

def freed (r : Request Value) := {r.mem with held := r.mem.held - r.deq.cap}
def args (r : Request Value) : Slots := #[some r.deq.owner]
def spec (r : Request Value) : Adapter.Call :=
  if r.deq.len = 0 then ⟨args r,r.mem,r.policy,0,true,#[none],freed r⟩
  else ⟨args r,r.mem,r.policy,0,false,args r,r.mem⟩

private def code : List Instr :=
  [.step (.unpack 0 [1,2]) 1 1, .step (.releaseEmpty 1) 2 3, .ret true,
   .step (.pack 0 [1,2]) 4 4, .ret false]

private theorem executes (b : Body q code 2) (r : Request Value) :
    (spec r).runs p q (fixedCost.bound (spec r).units) := by
  let begin_ := args r ++ Array.replicate 2 none
  let fields : Slots := #[none,some r.deq.image.storage,word r.deq.head.toUInt64]
  have unpack : runOp r.policy begin_ r.mem (.unpack 0 [1,2])=.ok ⟨true,fields,r.mem⟩ := rfl
  by_cases z : r.deq.len = 0
  · rw [spec,if_pos z]
    change Returns p r.policy 4 (Machine.frame q (args r)) r.mem true #[none] (freed r)
    rw [Machine.frame,entry_vacant_locals b.vacant]
    let out := fields.set! 1 none
    have release : runOp r.policy fields r.mem (.releaseEmpty 1) =.ok ⟨true,out,freed r⟩ := by
      simp [bind,Except.bind,pure,Except.pure,runOp,liveAt,fields,Image.storage,Ring.image,z,out,freed]
    exact ⟨out,(step (b.site 0) unpack).trans ((step (b.site 1) release).trans (ret (b.site 2))),rfl⟩
  · rw [spec,if_neg z]
    change Returns p r.policy 4 (Machine.frame q (args r)) r.mem false (args r) r.mem
    rw [Machine.frame,entry_vacant_locals b.vacant]
    have retain : runOp r.policy fields r.mem (.releaseEmpty 1) =.ok ⟨false,fields,r.mem⟩ := by
      simp [bind,Except.bind,pure,Except.pure,runOp,liveAt,fields,Image.storage,Ring.image,z]
    have pack : runOp r.policy fields r.mem (.pack 0 [1,2])=.ok ⟨true,begin_,r.mem⟩ := rfl
    exact ⟨begin_,(step (b.site 0) unpack).trans ((step (b.site 1) retain).trans
      ((step (b.site 3) pack).trans (ret (b.site 4)))),rfl⟩

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation spec p q) := do
  return ⟨fixedCost,executes (←body? q code 2).down⟩

end Empty
end Vive.Core.Reference.Library.WordDeque.Transfer
