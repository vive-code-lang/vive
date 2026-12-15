-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Loop

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
def start (x : Input) (window fresh out data size group : Option Value := none) : Slots :=
  ([Bytes.view x.r.view,word x.offset,word x.count,out,window,fresh,group] ++
    List.replicate 7 none ++ Suffix.State.slots {} ++ [none,data,size]).toArray

def made (x : Input) := some (ContentKey.stored x.request.fresh)
def ready (x : Input) := start x (Bytes.view x.window) (made x)

theorem prepare (c : Body q (code name) 33) (x : Live) :
    goal p x (40+7*x.part.group) ⟨q,2,ready x.val⟩ := by
  let r := x.part
  let win := Bytes.view x.val.window
  let b := start x.val win none (made x.val)
  let f (group : Option Value := none) := start x.val win none none (x.carry 0) (word x.val.count) group
  let len := word r.len.toUInt64
  let z := f (word r.group.toUInt64)
  have move : runOp r.policy (ready x.val) r.mem (.move 5 3)=.ok ⟨true,b,r.mem⟩ := rfl
  have cells : x.carry 0=some x.val.request.fresh.data.owner := by
    unfold Live.carry Query.carry;rw [x.part.empty];rfl
  have open_ : runOp r.policy b r.mem (.unpack 3 [35,36])=.ok ⟨true,f none,r.mem⟩ := by
    unfold f;rw [cells];rfl
  have size : runOp r.policy (f none) r.mem (.len 6 4)=.ok ⟨true,f len,r.mem⟩ := rfl
  have parts : runOp r.policy (f len) r.mem (.bin .shr 6 (.reg 6) (.lit 3))=.ok ⟨true,z,r.mem⟩ := by
    unfold z;rw [←r.groups];rfl
  have pos : runOp r.policy z r.mem (.set 8 (.lit 0))=.ok ⟨true,row x 0 (x.carry 0),r.mem⟩ := rfl
  have rest := loop (p:=p) c x x.part.group (Nat.zero_add _) {}
  exact (Returns.before rest ((step (c.site 2) move).trans ((step (c.site 3) open_).trans
    ((step (c.site 4) size).trans ((step (c.site 5) parts).trans (step (c.site 6) pos)))))).extend (by omega)

end Vive.Core.Reference.Library.PackedKey.From
