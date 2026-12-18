-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Loop

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine

def spec (x : Input) : Adapter.Call :=
  ⟨args x none,x.r.mem,x.r.policy,x.r.group,true,out x,x.r.mem⟩

variable {q : CheckedProc} {p : Checked} (x : Input)
  (c : Body q code 35)

private def start (x : Input) (n m count result : Option Value := none) : Slots :=
  ([some (ContentKey.view x.k),Bytes.view x.r.view,result,n,m,count] ++
    List.replicate 9 none ++ Suffix.State.slots {} ++ [none,none,none]).toArray
private def sized (x : Input) := start x (word x.k.size) (word x.r.len.toUInt64)

include c in
private theorem leading (fit : x.fits) :
    goal p x (40+10*x.r.group) ⟨q,5,sized x⟩ := by
  let k := word x.k.size
  let n := word x.r.len.toUInt64
  let a := start x k n n
  let s := start x k n (word x.r.group.toUInt64)
  have len : runOp x.r.policy (sized x) x.r.mem (.len 5 1)=.ok ⟨true,a,x.r.mem⟩ := rfl
  have count : runOp x.r.policy a x.r.mem (.bin .shr 5 (.reg 5) (.lit 3))=.ok ⟨true,s,x.r.mem⟩ := by
    unfold s;rw [←x.r.groups];rfl
  have idx : runOp x.r.policy s x.r.mem (.set 7 (.lit 0))=.ok ⟨true,row x 0,x.r.mem⟩ := rfl
  have rest := loop (p:=p) c x fit x.r.group (Nat.zero_add _) x.initial {}
  exact (Returns.before rest ((step (c.site 5) len).trans ((step (c.site 6) count).trans
    (step (c.site 7) idx)))).extend (by omega)

include c in
private theorem inspectSize :
    goal p x (41+10*x.r.group) ⟨q,2,sized x⟩ := by
  let f := sized x
  have test : runOp x.r.policy f x.r.mem (.cmp .eq (.reg 3) (.reg 4))=
      .ok ⟨x.k.size==x.r.len.toUInt64,f,x.r.mem⟩ := rfl
  have next : Returns p x.r.policy (40+10*x.r.group)
      ⟨q,if x.k.size==x.r.len.toUInt64 then 5 else 3,f⟩ x.r.mem true (out x) x.r.mem := by
    by_cases h : x.k.size=x.r.len.toUInt64
    · rw [beq_iff_eq.mpr h]
      exact leading x c h
    · rw [beq_eq_false_iff_ne.mpr h]
      let dst := start x (word x.k.size) (word x.r.len.toUInt64) none (word 0)
      have zero : runOp x.r.policy f x.r.mem (.scalar 2 (.boolSet false))=.ok ⟨true,dst,x.r.mem⟩ := rfl
      have miss : goal p x 2 ⟨q,3,f⟩ := by
        unfold goal out;rw [x.different h]
        exact ⟨dst,(step (c.site 3) zero).trans (ret (c.site 4)),rfl⟩
      exact Returns.extend miss (by omega)
  exact (next.before (step (c.site 2) test)).extend (by omega)

include c in
private theorem equal :
    goal p x (43+10*x.r.group) (frame q (args x none)) := by
  let initial := start x
  let mid := start x (word x.k.size)
  have blank : args x none ++ Array.replicate 35 none=initial := by
    apply Array.toList_inj.mp
    rw [Array.toList_append,Array.toList_replicate];rfl
  have size : runOp x.r.policy initial x.r.mem (.scalar 3 (.project 0 ⟨true,[1]⟩))=.ok ⟨true,mid,x.r.mem⟩ := rfl
  have len : runOp x.r.policy mid x.r.mem (.len 4 1)=.ok ⟨true,sized x,x.r.mem⟩ := rfl
  unfold goal
  rw [frame,entry_vacant_locals c.vacant,blank]
  exact (Returns.before (inspectSize x c) ((step (c.site 0) size).trans (step (c.site 1) len))).extend (by omega)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← body? q code 35
  return ⟨⟨43,10⟩,fun x => equal x c.down⟩

end Vive.Core.Reference.Library.PackedKey.BytesMatch
