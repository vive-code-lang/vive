-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Read
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.PackedKey.Export
open Machine Adapter

private def code (name : String) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[1]⟩)) 1 1,.step (.call name [] [0,1,2,3] []) 2 3,
   .ret true,.ret false]

private theorem returns (x : Input) (a : Worker p (Implementation Request.spec p))
    (c : Body q (code a.name) 1) : x.spec.runs p q (a.cert.cost.bound x.full.groups+3) := by
  let row := x.full.args
  have done (b : Bool) (m) : Returns p x.policy 1 ⟨q,if b then 2 else 3,row⟩ m b x.args m := by
    cases b
    · exact ⟨_,ret (c.site 3),rfl⟩
    · exact ⟨_,ret (c.site 2),rfl⟩
  have sub := a.cert.executes x.full
  let ok := decide x.full.valid
  let final := x.full.result
  change Returns p x.policy (a.cert.cost.bound x.full.groups) (frame _ row) x.mem ok row final at sub
  have call := a.call (s:=row) (c.site 1) rfl sub (Nat.le_refl _) rfl (done ok final)
  have size_ : runOp x.policy (x.args++Array.replicate 1 none) x.mem (.scalar 3 (.project 0 ⟨true,[1]⟩))=
      .ok ⟨true,row,x.mem⟩ := rfl
  unfold Call.runs
  rw [frame,entry_vacant_locals c.vacant]
  exact call.before (step (c.site 0) size_)

variable [DecidableEq Instr]
def whole? (p : Checked) (q : CheckedProc) : Option (Implementation Input.spec p q) := do
  let a ← Worker.find? p q 1 (certify? p)
  let c ← body? q (code a.name) 1
  return ⟨⟨a.cert.cost.fixed+3,a.cert.cost.rate⟩,fun x=>by
    have run:=returns x a c.down
    change x.spec.runs _ _ (a.cert.cost.fixed+3+a.cert.cost.rate*x.full.groups)
    rw [Nat.add_right_comm]
    exact run⟩

private def profile := "A packed key with exactly ceil(byte count / 8) words and a backed writable destination whose length fits a word"
private def frame_ := "Preserves the key, destination descriptor and memory outside the requested byte window"
private def count_ := "number of complete eight-byte packets requested"
def prefixRule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Export.Request.spec" profile
  "Writes the requested byte prefix at the destination offset"
  "Refuses an oversized prefix or an out-of-bounds destination without writing" frame_ count_
  Request.spec (Forward.read? 4 (fun _ => ⟨rfl,rfl⟩) certify?)
def fullRule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Export.Input.spec" profile
  "Writes the whole key at the destination offset"
  "Refuses an out-of-bounds destination without writing" frame_ count_
  Input.spec (Forward.read? 3 (fun _ => ⟨rfl,rfl⟩) whole?)
end Vive.Core.Reference.Library.PackedKey.Export
