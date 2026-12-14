-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesHash.Finish

namespace Vive.Core.Reference.Library.PackedKey.BytesHash
open Machine
variable {p : Checked} {q : CheckedProc}
  (c : Body q (code a no) 34) (r : Query)
include c

private theorem more (i : Nat) (h : i<r.group) (k : Stroke)
    (next : ∀ k,goal p r n ⟨q,8,row r (i+1) (r.state (i+1)) k⟩) :
    goal p r (n+8) ⟨q,8,row r i (r.state i) k⟩ := by
  let s := r.state i
  let x := r.packet i
  let idx := {k with prev:=word i.toUInt64}
  let pos := {idx with offset:=word (8*i).toUInt64}
  let val := {pos with value:=word x}
  let f := row r i s k
  let g := row r i s idx
  let t := row r i s pos
  let u (a : UInt64) := row r i a val
  let v := row r (i+1) (r.state (i+1)) val
  have cmp : IR.Cmp.lt.eval i.toUInt64 r.group.toUInt64=true := by
    rw [cmp_lt (Nat.lt_trans h r.small) r.small,decide_eq_true h]
  have guard_ : runOp r.policy f r.mem (.cmp .lt (.reg 10) (.reg 6))=.ok ⟨true,f,r.mem⟩ := by rw [←cmp];rfl
  have copy : runOp r.policy f r.mem (.set 9 (.reg 10))=.ok ⟨true,g,r.mem⟩ := rfl
  have at_ : runOp r.policy g r.mem (.bin .mul 12 (.reg 10) (.lit 8))=.ok ⟨true,t,r.mem⟩ := by
    unfold t pos;rw [←Query.stride];rfl
  have get : runOp r.policy t r.mem (.byteLoad 11 0 (.reg 12) .u64be)=.ok ⟨true,u s,r.mem⟩ :=
    r.load i h t rfl rfl
  have xor_ : runOp r.policy (u s) r.mem (.bin .xor 5 (.reg 5) (.reg 11))=.ok ⟨true,u (s ^^^ x),r.mem⟩ := rfl
  have mul : runOp r.policy (u (s ^^^ x)) r.mem (.bin .mul 5 (.reg 5) (.lit 1099511628211))=
      .ok ⟨true,u (r.state (i+1)),r.mem⟩ := by rw [r.next i (Nat.lt_of_lt_of_le h r.complete)];rfl
  have inc : runOp r.policy (u (r.state (i+1))) r.mem (.bin .add 10 (.reg 10) (.lit 1))=.ok ⟨true,v,r.mem⟩ := by
    unfold v row;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add ..];rfl
  have rest : Returns p r.policy n ⟨q,8,v⟩ r.mem true (out r) r.mem := next val
  exact rest.before ((step (c.site 8) guard_).trans ((step (c.site 9) copy).trans ((step (c.site 10) at_).trans
    ((step (c.site 11) get).trans ((step (c.site 12) xor_).trans ((step (c.site 13) mul).trans
      ((step (c.site 14) inc).trans (jump (c.site 15)))))))))

theorem loop (left : Nat) (h : i+left=r.group) (k : Stroke) :
    goal p r (42+8*left) ⟨q,8,row r i (r.state i) k⟩ := by
  induction left generalizing i k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    let f := row r r.group (r.state r.group) k
    have cmp : IR.Cmp.lt.eval r.group.toUInt64 r.group.toUInt64=false := by
      rw [cmp_lt r.small r.small,decide_eq_false (Nat.lt_irrefl _)]
    have guard_ : runOp r.policy f r.mem (.cmp .lt (.reg 10) (.reg 6))=.ok ⟨false,f,r.mem⟩ := by rw [←cmp];rfl
    have rest := tail (p:=p) r c k
    exact Returns.before rest (step (c.site 8) guard_)
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more c r i (by omega) k (ih (by omega))

end Vive.Core.Reference.Library.PackedKey.BytesHash
