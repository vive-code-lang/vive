-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesHash.Loop

/-! A borrowed query hashes exactly the words and byte count of its
    stored key. No byte value, including a trailing zero, is reserved. -/
namespace Vive.Core.Reference.Library.PackedKey.BytesHash
open Machine

def spec (r : Query) : Adapter.Call :=
  ⟨args r none,r.mem,r.policy,r.group,true,out r,r.mem⟩

variable {q : CheckedProc} {p : Checked} (r : Query)
variable (a : Worker p (fun w => PLift (Body w Extent.code 3)))
variable {no : Nat} (c : Body q (code a.name no) 34)

private def start (r : Query) (w s len group rem_ : Option Value := none) : Slots :=
  ([Bytes.view r.view,none,none,word r.len.toUInt64,w,s,group,len,rem_,none,none,none,none,none,none,none] ++
    Suffix.State.slots {}).toArray

include c in
private theorem leading :
    goal p r (48+8*r.group) ⟨q,2,start r (word r.width.toUInt64)⟩ := by
  let f := start r (word r.width.toUInt64)
  let u (s : UInt64) := start r (word r.width.toUInt64) (word s)
  let w := Digest.seed ^^^ r.width.toUInt64
  let v := start r (word r.width.toUInt64) (word (r.state 0)) (word r.len.toUInt64)
  let z := start r (word r.width.toUInt64) (word (r.state 0)) (word r.len.toUInt64)
    (word r.group.toUInt64) (word r.rem.toUInt64)
  have seed : runOp r.policy f r.mem (.set 5 (.lit Digest.seed))=.ok ⟨true,u Digest.seed,r.mem⟩ := rfl
  have xor_ : runOp r.policy (u Digest.seed) r.mem (.bin .xor 5 (.reg 5) (.reg 4))=.ok ⟨true,u w,r.mem⟩ := rfl
  have fold : runOp r.policy (u w) r.mem (.bin .mul 5 (.reg 5) (.lit 1099511628211))=
      .ok ⟨true,u (r.state 0),r.mem⟩ := by rw [r.first];rfl
  have read_ : runOp r.policy (u (r.state 0)) r.mem (.len 7 0)=.ok ⟨true,v,r.mem⟩ := rfl
  have div : runOp r.policy v r.mem (.divmod 6 8 (.reg 7) (.lit 8))=.ok ⟨true,z,r.mem⟩ := by
    unfold z;rw [←r.div,←r.mod];rfl
  have idx : runOp r.policy z r.mem (.set 10 (.lit 0))=.ok ⟨true,row r 0 (r.state 0),r.mem⟩ := rfl
  have rest := loop (p:=p) c r r.group (Nat.zero_add _) {}
  apply Returns.extend (Returns.before rest ((step (c.site 2) seed).trans ((step (c.site 3) xor_).trans
    ((step (c.site 4) fold).trans ((step (c.site 5) read_).trans ((step (c.site 6) div).trans (step (c.site 7) idx)))))))
  omega

include c in
private theorem opens (rest : goal p r n ⟨q,2,start r (word r.width.toUInt64)⟩) :
    goal p r (6+n+1) (frame q (args r none)) := by
  have sub := Extent.rounded (p:=p) (pol:=r.policy) (m:=r.mem) a.cert.down r.len r.sized
  have e : Returns p r.policy (5+1+n) ⟨q,1,start r⟩ r.mem true (out r) r.mem :=
    a.call (c.site 1) rfl sub (Nat.le_refl _) rfl rest
  let initial := (start r).set! 3 none
  have blank : args r none ++ Array.replicate 34 none=initial := by
    apply Array.toList_inj.mp;rw [Array.toList_append,Array.toList_replicate];rfl
  have first : runOp r.policy initial r.mem (.len 3 0)=.ok ⟨true,start r,r.mem⟩ := rfl
  unfold goal
  rw [frame,entry_vacant_locals c.vacant,blank]
  exact e.before (step (c.site 0) first)

include c in
private theorem hashes :
    goal p r (55+8*r.group) (frame q (args r none)) := by
  have e := opens r a c (leading r a c)
  exact Returns.extend e (by omega)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let a ← Worker.find? p q 1 (fun w => body? w Extent.code 3)
  -- Division by eight always succeeds. Callers can have different refusal edges.
  let .step _ _ no ← q.code[6]? | none
  let c ← body? q (code a.name no) 34
  return ⟨⟨55,8⟩,fun r => hashes r a c.down⟩

end Vive.Core.Reference.Library.PackedKey.BytesHash
