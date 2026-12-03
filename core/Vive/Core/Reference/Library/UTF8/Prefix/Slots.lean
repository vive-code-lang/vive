-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Model

/-! The borrowed-prefix helper receives the view, position,
    logical end and remaining extent. Its bounded loop writes
    a leading packet of the selected width. -/
namespace Vive.Core.Reference.Library.UTF8.Prefix

open Adapter
abbrev Width := Fin 8
def size (w : Width) := w.val+1
theorem fit (w : Width) : size w ≤ 8 := w.isLt
private theorem full (x : Live) : x.val.limit ≤ 8 := Nat.min_le_right ..
def classify (x : Live) : Width := ⟨x.val.limit-1,by have := full x; omega⟩
abbrev Input := Sample classify
abbrev cur (x : Input w) := x.val.val

theorem width (x : Input w) : (cur x).limit=size w := by
  have pos : 0 < (cur x).limit := positive _ x.val.property
  have h : (cur x).limit-1 = w.val := congrArg Fin.val x.property
  unfold size; omega
theorem fits (x : Input w) : size w ≤ (cur x).room := by rw [←width x]; exact limit_le _
theorem short (x : Input w) (h : size w < 8) : (cur x).room=size w := by
  have le : min (cur x).room 8 = size w := width x
  omega
theorem le (x : Input w) (h : j ≤ size w) : (cur x).i+j ≤ (cur x).r.len := by
  have n := fits x
  have a := (cur x).completes
  omega
theorem inside (x : Input w) (h : j < size w) : (cur x).i+j < (cur x).r.len := by
  have n := le x (show j+1 ≤ size w from h); omega

def frame (x : Cursor) (out : Option Value) :=
  #[Bytes.view x.r.view,word x.i.toUInt64,word x.r.len.toUInt64,word x.room.toUInt64,out]
def spec (x : Live) : Call :=
  let v := x.val
  ⟨frame v none,v.r.mem,v.r.policy,0,true,frame v (word v.packet),v.r.mem⟩

inductive Mark where | pos (i : Nat) | len | room | acc (i : Nat) | byte (i : Nat) | shifted (i : Nat)
  deriving DecidableEq
abbrev Frame := Template Mark Unit
abbrev Slot := Symbol Mark Unit
def reg (n : Mark) : Slot := .word (.ref n)
def accumulator (i : Nat) : Number Mark := if i=0 then .lit 0 else .ref (.acc i)
def slots (out : Slot) : Frame := #[.object (),reg (.pos 0),reg .len,reg .room,out]
def env (x : Input w) : Env Mark Unit :=
  let c := cur x
  { scalar
      | .pos i => (c.i+i).toUInt64
      | .len => c.r.len.toUInt64
      | .room => c.room.toUInt64
      | .acc i => Bytes.Lanes.buffer c.data i
      | .byte i => (c.data i).toUInt64
      | .shifted i => Bytes.Lanes.forward (c.data i).toUInt64 (7-i)
    object _ := .byteView c.r.view
    policy := c.r.policy
    memory _ := c.r.mem }
theorem acc (x : Input w) (i) : (env x).number (accumulator i) = Bytes.Lanes.buffer (cur x).data i := by
  cases i
  · exact (Bytes.Lanes.blank _).symm
  · rfl
def pattern (w : Width) : Pattern Mark Unit := ⟨slots .vacant,true,slots (reg (.acc (size w))),0⟩
theorem meaning (w) (x : Input w) : (pattern w).eval (env x) = spec x.val := by
  unfold pattern
  rw [←width x]
  rfl

end Vive.Core.Reference.Library.UTF8.Prefix
