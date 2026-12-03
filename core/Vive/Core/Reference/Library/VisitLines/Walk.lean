-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Bytes
import Vive.Core.Reference.Library.Execution

/-! An executable synchronous line provider. Each turn
    calls the actual checked handler, with the edited
    receiver from the preceding turn. A refusal or fault
    ends the scan before the next callback. -/
namespace Vive.Core.Reference.Library.VisitLines

inductive Reply where
  | returned (receiver : Value) (value : Option UInt64)
  | fault (why : String)

structure Turn where
  input : ByteView
  receiver : Value
  reply : Reply

structure Journal where
  turns : List Turn
  last : Reply
  mem : Memory

def Journal.before (j : Journal) (turn : Turn) := {j with turns := turn :: j.turns}
def args (ctx : Value) (data : ByteView) : Slots := #[some ctx,some (.byteView data),none]
def published (ctx : Value) (data : ByteView) (value : Option UInt64) : Slots := #[some ctx,some (.byteView data),value.map Value.word]

def decode : Machine.Stop → Result Reply
  | .fault why => .ok (.fault why)
  | .returned tag slots => do
    let self ← liveAt slots 0
    if tag then return .returned self (some (← readArg slots (.reg 2)))
    return .returned self none

abbrev Operation := Value → ByteView → Memory → Result (Reply × Memory)

def invoke (p : Checked) (policy : RunPolicy) (q : CheckedProc) (fuel : Nat) : Operation := fun self data m => do
  let (stop,n) ← Machine.exec p policy fuel (Machine.frame q (args self data)) [] m
  return (←decode stop,n)

theorem decoded {value : Option UInt64} (h : Prefix (published self data value) slots) :
    decode (.returned value.isSome slots) = .ok (.returned self value) := by
  have ctx : slots[0]! = some self := h.read 0 (show 0<3 by decide)
  have raw : slots[2]! = value.map Value.word := h.read 2 (show 2<3 by decide)
  rw [CallInventory.value_eq_join] at ctx raw
  cases value <;> simp only [decode,liveAt,readArg,ctx,raw,bind,Except.bind,pure,Except.pure,Option.isSome,Option.map,Bool.false_eq_true,↓reduceIte]

theorem invoke_of_returns {value : Option UInt64}
    (h : Returns p policy fuel (Machine.frame q (args init data)) m value.isSome (published self data value) n) :
    invoke p policy q fuel init data m = .ok (.returned self value,n) := by
  obtain ⟨out,exec,prefix_⟩ := h
  simp [invoke,exec,decoded prefix_,bind,Except.bind,pure,Except.pure]

def issue (op : Operation) (ctx : Value) (m : Memory) (total : UInt64) : List ByteView → Result Journal
  | [] => .ok ⟨[],.returned ctx (some total),m⟩
  | part :: rest => do
    let (reply,n) ← op ctx part m
    let event := Turn.mk part ctx reply
    match reply with
    | .returned next (some w) =>
      let tail ← issue op next n (total+w) rest
      return tail.before event
    | _ => return ⟨[event],reply,n⟩

def walk (p : Checked) (policy : RunPolicy) (handler : CheckedProc) (fuel : Nat) (ctx : Value) (parent : ByteView) (m : Memory) :=
  issue (invoke p policy handler fuel) ctx m 0 (views m parent)

end Vive.Core.Reference.Library.VisitLines
