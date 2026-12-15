-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Extent

namespace Vive.Core.Reference.Library.PackedKey.Zero
open Machine
structure Input where
  n : UInt64
  policy : RunPolicy
  mem : Memory
namespace Input
variable (x : Input)
def groups := extent x.n.toNat
theorem fit : x.groups<2^64 := by
  have n : x.n.toNat<2^64 := x.n.toNat_lt
  unfold groups extent;omega
def fresh : Key :=
  ⟨⟨x.mem.owners,Array.replicate x.groups 0,by rw [Array.size_replicate];exact x.fit⟩,x.n⟩
theorem sized : x.fresh.sized := by unfold Key.sized fresh;rw [Array.size_replicate];rfl
def charge := Reference.request x.policy x.mem x.groups
def allowed := x.charge.1
def memory := if x.allowed then {x.charge.2 with owners:=x.mem.owners+1} else x.charge.2
def args (result : Option Value) := #[word x.n,result]
end Input

def spec (x : Input) : Adapter.Call :=
  ⟨x.args none,x.mem,x.policy,0,x.allowed,x.args (if x.allowed then some (ContentKey.stored x.fresh) else none),x.memory⟩

private def code (size : String) : List Instr :=
  [.step (.call size [] [0,3] []) 1 5,.step (.alloc 2 (.reg 3)) 2 5,
   .step (.set 4 (.reg 0)) 3 3,.step (.pack 1 [2,4]) 4 4,.ret true,.ret false]

private def row (x : Input) (data count result : Option Value := none) :=
  #[word x.n,result,data,word x.groups.toUInt64,count]

theorem allocate (x : Input) (f : Option Value → Slots)
    (cnt : readArg (f none) (.reg n)=.ok x.groups.toUInt64)
    (put : (f none).set! d (some x.fresh.data.owner)=f (some x.fresh.data.owner)) :
    runOp x.policy (f none) x.mem (.alloc d (.reg n))=
      .ok ⟨x.allowed,f (if x.allowed then some x.fresh.data.owner else none),x.memory⟩ := by
  have serial : x.charge.2.owners=x.mem.owners := by unfold Input.charge Reference.request;split <;>rfl
  simp only [runOp,cnt,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' x.fit,newOwner]
  unfold Input.memory Input.allowed
  rw [←Input.charge,serial]
  cases x.charge.1
  · rfl
  rw [if_pos rfl,←put]
  rfl

variable {q : CheckedProc} {p : Checked} (x : Input)
  (a : Worker p (fun w => PLift (Body w Extent.code 3))) (c : Body q (code a.name) 3)
include c

private theorem creates : Returns p x.policy 4 ⟨q,1,row x⟩ x.mem x.allowed (spec x).out x.memory := by
  let obj := some x.fresh.data.owner
  let dst := some (ContentKey.stored x.fresh)
  have next : Returns p x.policy 3 ⟨q,if x.allowed then 2 else 5,row x (if x.allowed then obj else none)⟩ x.memory
      x.allowed (x.args (if x.allowed then dst else none)) x.memory := by
    cases x.allowed with
    | false =>
      have no : Returns p x.policy 1 ⟨q,5,row x⟩ x.memory false (x.args none) x.memory := ⟨_,ret (c.site 5),rfl⟩
      exact no.extend (by decide)
    | true =>
      refine ⟨row x none none dst,?_,rfl⟩
      calc
        _ = run p x.policy q x.memory 2 3 (row x obj (word x.n)) := step (ok:=true) (c.site 2) rfl
        _ = run p x.policy q x.memory 1 4 (row x none none dst) := step (ok:=true) (c.site 3) rfl
        _ = _ := ret (c.site 4)
  exact next.before (step (c.site 1) (allocate x (fun data => row x data) rfl rfl))

private theorem zeroed : (spec x).runs p q 10 := by
  have sub := Extent.rounded (p:=p) (pol:=x.policy) (m:=x.mem) a.cert.down x.n.toNat x.n.toNat_lt
  unfold Extent.args at sub
  rw [show x.n.toNat.toUInt64=x.n from UInt64.ofNat_toNat] at sub
  let f := #[word x.n,none,none,none,none]
  have blank : x.args none ++ Array.replicate 3 none=f := rfl
  have rest := creates x a c
  have e : Returns p x.policy 10 ⟨q,0,f⟩ x.mem x.allowed (spec x).out x.memory :=
    a.call (s:=f) (c.site 0) rfl sub (Nat.le_refl _) rfl rest
  change Returns p x.policy 10 (frame q (x.args none)) x.mem x.allowed (spec x).out x.memory
  rw [frame,entry_vacant_locals c.vacant,blank]
  exact e

omit c in
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let a ← Worker.find? p q 0 (fun w => body? w Extent.code 3)
  let c ← body? q (code a.name) 3
  return ⟨⟨10,0⟩,fun x => zeroed x a c.down⟩

end Vive.Core.Reference.Library.PackedKey.Zero
