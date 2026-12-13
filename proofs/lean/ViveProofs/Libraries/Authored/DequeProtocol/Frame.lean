-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Model
import ViveProofs.Libraries.Authored.DequeProtocol.Plan

namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference Library Collection

def role (a b c d e f : Nat) := Value.record [Ring.val a,Ring.val b,Ring.val c,Ring.val d,Ring.val e,Ring.val f]
def flag (hit : Bool) : Nat := if hit then 1 else 0
def Scan.token (s : Scan) := role s.base s.size s.back (flag s.found) s.start s.offset
def Scan.pending (s : Scan) := role s.base s.middle s.remaining s.back s.start s.offset
def root (r : Ring.Request) := Value.reference r.ring.value
def initial (r : Ring.Request) :=
  r.call [root r,none] (some [root r,(Scan.initial r.ring).token])

structure Search extends Ring.Request where
  scan : Scan
  sound : scan.Valid ring

namespace Search
variable (s : Search)
def args : List (Option Value) := [root s.toRequest,s.scan.token,none,none]
def probe :=
  s.toRequest.call s.args (if s.scan.active then
    some [root s.toRequest,none,s.scan.pending,Value.reference (s.ring.at_ s.scan.logical)] else none)
def result :=
  s.toRequest.call s.args (if s.scan.active then none else
    some [root s.toRequest,none,Ring.val s.scan.pos,Ring.val (flag s.scan.found)])
def env (word : UInt64) : Input := { s.toRequest.input with
  scalar
    | "base" => s.scan.base.toUInt64 | "size" => s.scan.size.toUInt64
    | "back" => s.scan.back.toUInt64 | "found" => (flag s.scan.found).toUInt64
    | "start" => s.scan.start.toUInt64 | "offset" => s.scan.offset.toUInt64
    | "mid" => s.scan.middle.toUInt64 | "remaining" => s.scan.remaining.toUInt64
    | "order" => word | _ => s.ring.head.toUInt64 }
end Search

structure Reply extends Search where
  ready : scan.active
  word : UInt64
def Reply.order (r : Reply) (part : Bool) :=
  if part then (if r.word.toNat=0 then 2 else 0) else r.word.toNat
def Reply.respond (part : Bool) (r : Reply) :=
  let a := [some (root r.toRequest),some r.scan.pending,some (.word r.word),none]
  let b := [some (root r.toRequest),none,some (.word r.word),some (r.scan.next (r.order part)).token]
  r.toRequest.call a (if r.order part ≤ 2 then some b else none)

theorem evalRole (r : Input) (a b c d e f : Scalar) :
    value r (Plan.role a b c d e f) = role (index r a) (index r b) (index r c) (index r d) (index r e) (index r f) := by
  simp [Plan.role,role,index,Ring.val]

theorem begin_ (r : Ring.Request) : Plan.initial.spec r.input = initial r := by
  have view : value r.input Plan.root = root r := congrArg Value.reference r.ring_
  obtain ⟨i,first,second,ans⟩ := r.split [Plan.root,none] fun a =>
    [Plan.root,Plan.role Ring.Plan.head a (Ring.Plan.len-a) 0 Ring.Plan.head 0]
  unfold Plan.initial
  rw [Contract.spec,ans]
  simp only [Ring.Plan.split,interpret,List.map_cons,Option.map,view,evalRole,first,second,Ring.Request.head,Laws.atZero]
  rfl

namespace Search
variable (s : Search) (w : UInt64)
local notation "e" => s.env w
theorem fit : s.scan.Fits := Scan.Valid.fits s.scan s.valid s.sound
@[simp] theorem view : value e Plan.root = root s.toRequest := congrArg Value.reference s.toRequest.ring_
@[simp] theorem base : index e Plan.base=s.scan.base := UInt64.toNat_ofNat_of_lt' s.fit.base
@[simp] theorem size : index e Plan.size=s.scan.size := UInt64.toNat_ofNat_of_lt' s.fit.size
@[simp] theorem back : index e Plan.back=s.scan.back := UInt64.toNat_ofNat_of_lt' s.fit.back
@[simp] theorem start : index e Plan.start=s.scan.start := UInt64.toNat_ofNat_of_lt' s.fit.start
@[simp] theorem offset : index e Plan.offset=s.scan.offset := UInt64.toNat_ofNat_of_lt' s.fit.offset
@[simp] theorem middle : index e Plan.mid=s.scan.middle := UInt64.toNat_ofNat_of_lt' s.fit.middle
@[simp] theorem remaining : index e Plan.rem=s.scan.remaining := UInt64.toNat_ofNat_of_lt' s.fit.remaining
@[simp] theorem order : index e Plan.order=w.toNat := rfl
@[simp] theorem hit : index e Plan.hit=flag s.scan.found := by
  change (flag s.scan.found).toUInt64.toNat = _
  cases s.scan.found <;> rfl
@[simp] theorem token : value e Plan.scan=s.scan.token := by simp [Plan.scan,evalRole,Scan.token]
@[simp] theorem pending : value e (Plan.pending Plan.mid Plan.rem)=s.scan.pending := by
  simp [Plan.pending,evalRole,Scan.pending]
end Search
end ViveProofs.Libraries.Authored.DequeProtocol
