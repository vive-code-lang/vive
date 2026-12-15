-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Loop

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine

def start (x : Input) (window words data size group : Option Value := none) : Slots :=
  ([Bytes.view x.r.view,word x.offset,word x.count,none,window,data,words,size,group] ++
    List.replicate 7 none ++ Suffix.State.slots {} ++ [none]).toArray

def measured (x : Input) (data : Option Value) :=
  start x (Bytes.view x.window) (word x.request.groups.toUInt64) data

theorem prepare (c : Body q (code name) 33) (x : Live) :
    goal p x (39+7*x.part.group) ⟨q,3,measured x.val (some x.val.request.fresh.data.owner)⟩ := by
  let r := x.part
  let f (group : Option Value := none) :=
    start x.val (Bytes.view x.val.window) (word x.val.request.groups.toUInt64) (x.carry 0) (word x.val.count) group
  let len := word r.len.toUInt64
  let z := f (word r.group.toUInt64)
  have cells : x.carry 0=some x.val.request.fresh.data.owner := by
    unfold Live.carry Query.carry;rw [x.part.empty];rfl
  have copy : runOp r.policy (measured x.val (some x.val.request.fresh.data.owner)) r.mem (.set 7 (.reg 2))=
      .ok ⟨true,f none,r.mem⟩ := by
    unfold f;rw [cells];rfl
  have size : runOp r.policy (f none) r.mem (.len 8 4)=.ok ⟨true,f len,r.mem⟩ := rfl
  have parts : runOp r.policy (f len) r.mem (.bin .shr 8 (.reg 8) (.lit 3))=.ok ⟨true,z,r.mem⟩ := by
    unfold z;rw [←r.groups];rfl
  have pos : runOp r.policy z r.mem (.set 10 (.lit 0))=.ok ⟨true,row x 0 (x.carry 0),r.mem⟩ := rfl
  have rest := loop (p:=p) c x x.part.group (Nat.zero_add _) {}
  exact (Returns.before rest ((step (c.site 3) copy).trans
    ((step (c.site 4) size).trans ((step (c.site 5) parts).trans (step (c.site 6) pos))))).extend (by omega)

end Vive.Core.Reference.Library.PackedKey.From
