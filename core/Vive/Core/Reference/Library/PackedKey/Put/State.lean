-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Put.Model
import Vive.Core.Reference.Library.Adapter.Projection

namespace Vive.Core.Reference.Library.PackedKey.Put
open Adapter
abbrev Phase := Option Bool
def which (x : Request) : Phase := if x.packed then some x.accepted else none
abbrev Input := Sample which
inductive Obj where | old | changed | bytes | key | offer deriving DecidableEq
abbrev Slot := Symbol Unit Obj

theorem packs (x : Input s) : x.val.packed=s.isSome := by
  have e : (if x.val.packed then some x.val.accepted else none)=s := x.property
  cases a : x.val.packed <;>simpa [a] using congrArg Option.isSome e

theorem stores (x : Input (some b)) : x.val.accepted=b := by
  have e : (if x.val.packed then some x.val.accepted else none)=some b := x.property
  rw [packs x] at e;exact Option.some.inj e

def env (s : Phase) (x : Input s) : Env Unit Obj where
  scalar _ := x.val.r.len.toUInt64
  object
    | .old => x.val.table.owner x.val.read
    | .changed => (x.val.write.final .upsert).owner x.val.read
    | .bytes => .byteView x.val.r.view
    | .key => ContentKey.stored x.val.offer
    | .offer => x.val.proposal
  policy := x.val.r.policy
  memory
    | 0 => x.val.r.mem
    | 1 => x.val.pack.memory
    | 2 => x.val.after
    | _ => x.val.released
  units := x.val.work

def len : Slot := .word (.ref ())
def packing (b : Bool) : Template Unit Obj :=
  #[.object .bytes,.word (.lit 0),len,if b then .object .key else .vacant]
def writing (b : Bool) : Template Unit Obj :=
  if b then #[.object .changed,.vacant,.vacant] else #[.object .old,.object .key,.object .offer]
def pattern (s : Phase) : Pattern Unit Obj :=
  let a : Template Unit Obj := #[.object .old,.object .bytes,.object .offer]
  match s with
  | none => ⟨a,false,a,1⟩
  | some false => ⟨a,false,a,3⟩
  | some true => ⟨a,true,#[.object .changed,.object .bytes,.vacant],2⟩

theorem meaning (s : Phase) (x : Input s) :
    (pattern s).eval (env s x)=x.val.spec := by
  simp only [Request.spec,Request.out,Request.result,Request.memory,Request.ok,packs x]
  cases s with
  | none => rfl
  | some b => rw [stores x];cases b <;> rfl

theorem copyCall (x : Input s) :
    From.spec x.val.pack=⟨(env s x).slots (packing false),x.val.r.mem,x.val.r.policy,x.val.pack.count.toNat/8,
      s.isSome,(env s x).slots (packing s.isSome),x.val.pack.memory⟩ := by
  unfold From.spec;rw [dif_pos x.val.full,show x.val.pack.request.allowed=s.isSome from packs x]
  cases s <;>rfl

def layout := Raw.scalar 3 false [1,2]
def putCall := layout.spec (WordMap.Write.spec (K:=Key) .upsert)
theorem writeCall (x : Input (some b)) :
    putCall x.val.write=⟨(env (some b) x).slots (writing false),x.val.pack.memory,x.val.r.policy,x.val.write.units,
      b,(env (some b) x).slots (writing b),x.val.after⟩ := by
  have h : x.val.write.allocation.ok=b := stores x
  simp only [putCall,Layout.spec,Function.comp_apply,WordMap.Write.spec,WordMap.Write.Request.output,h]
  cases b
  · rw [x.val.write.denied .upsert h];rfl
  · rfl

end Vive.Core.Reference.Library.PackedKey.Put
