-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.SetByte.Model

namespace Vive.Core.Reference.Library.PackedKey.SetByte
open Machine Adapter

private def code (name : String) : List Instr :=
  [.step (.set 4 (.lit 1)) 1 1,.step (.cmp .le (.reg 2) (.lit 255)) 2 5,
   .step (.bin .shl 3 (.reg 2) (.lit 56)) 3 3,.step (.call name [] [0,1,3,4] []) 4 5,
   .ret true,.ret false]

private def row (x : Input) (k : Key) (v : Option Value) :=
  #[some (ContentKey.stored k),word x.i,word x.byte,v,word 1]

variable {p : Checked} {q : CheckedProc} (x : Input)
    (a : Worker p (Implementation Edit.Request.spec p)) (c : Body q (code a.name) 2)
include c

private theorem end_ (ok : Bool) (k : Key) (v : Option Value) :
    Returns p x.policy 1 ⟨q,if ok then 4 else 5,row x k v⟩ x.mem ok (x.args k) x.mem := by
  cases ok
  · exact ⟨_,ret (c.site 5),rfl⟩
  · exact ⟨_,ret (c.site 4),rfl⟩

private theorem narrow :
    Returns p x.policy (a.cert.cost.bound 0+3) ⟨q,2,row x x.k none⟩ x.mem
      (decide x.edit.valid) (x.args x.edit.result) x.mem := by
  let v := word x.edit.wire
  have shift : runOp x.policy (row x x.k none) x.mem (.bin .shl 3 (.reg 2) (.lit 56))=
      .ok ⟨true,row x x.k v,x.mem⟩ := rfl
  have call : Returns p x.policy (a.cert.cost.bound 0+2) ⟨q,3,row x x.k v⟩ x.mem
      (decide x.edit.valid) (x.args x.edit.result) x.mem := by
    have sub := a.cert.executes x.edit
    let slots (k : Key) := #[some (ContentKey.stored k),word x.i,v,word 1]
    let flag := decide x.edit.valid
    change Returns p x.policy (a.cert.cost.bound 0) (frame _ (slots x.k)) x.mem flag (slots x.edit.result) x.mem at sub
    exact a.call (s:=row x x.k v) (c.site 3) rfl sub (Nat.le_refl _) rfl (end_ x a c flag x.edit.result v)
  exact call.before (step (c.site 2) shift)

private theorem replace : x.spec.runs p q (a.cert.cost.bound 0+5) := by
  let initial := x.args x.k ++ Array.replicate 2 none
  have rest : Returns p x.policy (a.cert.cost.bound 0+3)
      ⟨q,if x.narrow then 2 else 5,row x x.k none⟩ x.mem x.ok (x.args x.result) x.mem := by
    unfold Input.ok Input.result
    cases x.narrow
    · exact (end_ x a c false _ _).extend (by omega)
    · exact narrow x a c
  have init : runOp x.policy initial x.mem (.set 4 (.lit 1))=.ok ⟨true,row x x.k none,x.mem⟩ := rfl
  have test : runOp x.policy (row x x.k none) x.mem (.cmp .le (.reg 2) (.lit 255))=
      .ok ⟨x.narrow,row x x.k none,x.mem⟩ := rfl
  unfold Call.runs
  rw [frame,entry_vacant_locals c.vacant]
  exact rest.before ((step (c.site 0) init).trans (step (c.site 1) test))

omit c in
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation Input.spec p q) := do
  let a ← Worker.find? p q 3 (Edit.certify? p)
  let c ← body? q (code a.name) 2
  return ⟨⟨a.cert.cost.bound 0+5,0⟩,fun x => replace x a c.down⟩
end Vive.Core.Reference.Library.PackedKey.SetByte
