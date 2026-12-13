-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeTransfer.Model
import Vive.Core.Reference.Library.WordDeque.Reserve.Model
import Vive.Core.Reference.Library.WordDeque.Init.Model

/-! Reserve or allocate before moving any resident. Refusal
    keeps both owners and records the exact allocation attempt. -/
namespace ViveProofs.Libraries.Authored.DequeTransfer
open Vive.Core Reference Library WordDeque

structure Append extends Request where
  donor : Ring
  original : donor.Valid

namespace Append
variable (a : Append)
def need : Request := {a.toRequest with a:=a.donor.len.toUInt64}
def space := Reserve.result a.need false
def combined := {a.space.deq with items:=a.deq.items++a.donor.items}
def empty : Ring := {a.donor with items:=[]}
def args : Slots := #[some a.deq.owner,some a.donor.owner]
def output : Slots := if a.space.ok then #[some a.combined.owner,some a.empty.owner] else a.args
def spec : Adapter.Call := ⟨a.args,a.mem,a.policy,a.donor.len,a.space.ok,a.output,a.space.mem⟩
theorem same : a.space.deq.items=a.deq.items := (Reserve.preserves a.need false).items
theorem refused (h : a.space.ok=false) : a.space.deq=a.deq := ((Reserve.preserves a.need false).refusal h).1
def move (ok : a.space.ok) : Run :=
  ⟨a.donor,a.space.deq,0,a.original,(Reserve.preserves a.need false).valid,Nat.zero_le _,by
    have enough := Reserve.reserved ok
    change a.deq.len+a.donor.len.toUInt64.toNat ≤ a.space.deq.cap at enough
    rw [UInt64.toNat_ofNat_of_lt' a.original.length] at enough
    simpa [Ring.len,a.same] using enough⟩
theorem joined (ok) : (a.move ok).joined=a.combined := by simp [Run.joined,move,combined,a.same]
theorem rest (ok) : (a.move ok).rest=a.empty := rfl
end Append

namespace Split
variable (s : Request)
abbrev cut := s.a.toNat
abbrev fits := cut s ≤ s.deq.len
abbrev size := s.deq.len-cut s
def init : Init.Request := ⟨(size s).toUInt64,s.policy,s.mem⟩
def before := {s.deq with items:=s.deq.items.take (cut s)}
def suffix (d : Ring) := {d with items:=s.deq.items.drop (cut s)}
def args : Slots := #[some s.deq.owner,word s.a,none]
def output : Option Ring → Slots
  | none => args s
  | some d => #[some (before s).owner,word s.a,some (suffix s d).owner]
def spec : Adapter.Call :=
  if fits s then ⟨args s,s.mem,s.policy,size s,(init s).result.isSome,output s (init s).result,(init s).final⟩
  else ⟨args s,s.mem,s.policy,size s,false,args s,s.mem⟩
def move (ok : fits s) (h : (init s).result=some d) : Run :=
  ⟨s.deq,d,cut s,s.valid,(Init.Request.success h).2.1,ok,by
    have space := (Init.Request.success h).2.2.1
    have len : d.len=0 := congrArg Ring.len (Init.Request.success h).1
    have low : size s<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) s.valid.length
    rw [len,Nat.zero_add]
    change (size s).toUInt64.toNat≤_ at space
    rwa [UInt64.toNat_ofNat_of_lt' low] at space⟩
theorem joined (ok : fits s) (h : (init s).result=some d) : (move s ok h).joined=suffix s d := by
  have empty : d.items=[] := congrArg Ring.items (Init.Request.success h).1
  simp [move,Run.joined,suffix,empty]
end Split
end ViveProofs.Libraries.Authored.DequeTransfer
