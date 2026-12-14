-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Append.Bytes
import Vive.Core.Reference.Library.BytePool.Reserve.Read

namespace Vive.Core.Reference.Library.BytePool.Append
open Machine Adapter
inductive Mark where | len | hash | start deriving DecidableEq
inductive Data where | query | arena | rows | proposal | room | more | filled | added deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev State := Sample Input.ok
abbrev Frame := Template Mark Part

def env (b : Bool) (s : State b) : Env Mark Data :=
  let x := s.val
  {scalar
    | .len => x.r.len.toUInt64
    | .hash => x.hash
    | .start => x.pool.bytes.size.toUInt64
   object
    | .query => .byteView x.r.view
    | .arena => x.pool.data
    | .rows => x.pool.rows
    | .proposal => x.value
    | .room => x.reserve.result.data
    | .more => x.reserve.result.rows
    | .filled => x.inserted.data
    | .added => x.inserted.rows
   policy:=x.r.policy,memory:=fun m=>if m=0 then x.mem else x.reserve.memory,units:=x.r.len}

abbrev world (b : Bool) := World.structured (env b)
def atom (v : Data) : Slot := .object (.atom v)
def pool (a r : Data) : Slot := .object (.tuple [.atom a,.atom r])
def row : Part := .tuple [.word (.ref .start),.word (.ref .len),.atom .proposal]
def frame_ (a r : Data) (v : Slot) : Frame := #[pool a r,atom .query,.word (.ref .hash),v]
def more (a r : Data) : Frame := #[pool a r,.word (.lit 1),.word (.ref .len)]
def copy (a : Data) : Frame := #[atom a,atom .query]
def pattern (b : Bool) : Pattern Mark Part :=
  ⟨frame_ .arena .rows (atom .proposal),b,if b then frame_ .filled .added .vacant else frame_ .room .more (atom .proposal),1⟩

theorem meaning (b : Bool) (x : State b) : (pattern b).eval (world b x)=x.val.spec := by
  unfold Input.spec Input.result;rw [x.property];cases b <;>rfl

def worker? [DecidableEq Instr] (b : Bool) (p : Checked) :
    Summarize (world b) p := fun q s m =>
  let grow := Collection.Delegate.service 0 ⟨more .arena .rows,b,more .room .more,1⟩
    (env:=world b) (fun x=>x.val.reserve) (fun _=>Nat.zero_le _) (fun x=>by
      have ok : x.val.reserve.ok=b := x.property
      unfold Reserve.Input.spec;rw [ok];rfl) (Reserve.certify? p)
  grow q s m <|> if yes : b=true then
    Collection.Delegate.service 1 ⟨copy .room,true,copy .filled,1⟩ (env:=world b) (fun x=>x.val.copy)
      (fun x=>by rw [x.val.transfer (x.property.trans yes)];exact Nat.le_refl _)
      (fun x=>by rw [x.val.transfer (x.property.trans yes)];rfl)
      (ByteCopy.Append.reserved? p) q s m
  else none

end Vive.Core.Reference.Library.BytePool.Append
