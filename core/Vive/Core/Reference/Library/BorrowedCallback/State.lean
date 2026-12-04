-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.Payload
import Vive.Core.Reference.Library.Adapter.Structure

/-! The symbolic slots used by the checked reference reader for the two callback profiles. A successful index zero binds a reference to the actual first word of the supplied subarray. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

namespace Probe

structure Input (k : Kind) where
  bias : UInt64
  packet : Packet k
  provided : UInt64
  mem : Memory
  policy : RunPolicy

inductive Num where | bias | key | first | product | answer | provided deriving DecidableEq
inductive Obj where | item | weights deriving DecidableEq
abbrev Cell := Adapter.Symbol Num (Adapter.Payload Num Obj)
abbrev Cells := Adapter.Structured Num Obj

def Input.first (x : Input k) := (slice k x.packet)[0]?
def Input.weighted (x : Input k) := key k x.packet * x.first.getD 0

def scalar (s : Input k) : Num → UInt64
  | .bias => s.bias
  | .key => key k s.packet
  | .first => s.first.getD 0
  | .product => s.weighted
  | .answer => s.bias+s.weighted
  | .provided => s.provided

def source (s : Input k) : Obj → Value
  | .item => item k s.packet
  | .weights => data (slice k s.packet)

def state (s : Input k) : Adapter.Env Num Obj := ⟨scalar s,source s,s.policy,fun _ => s.mem,0,#[]⟩
abbrev Sample (k : Kind) (haveFirst : Option Bool) := {x : Input k // ∀ b, haveFirst = some b → x.first.isSome = b}
abbrev env k b (s : Sample k b) := (state s.val).structured

def number (x : Num) : Cell := .word (.ref x)
def self : Cell := .object (.ref (.tuple [.word (.ref .bias)]))
def item_ : Cell := .object (.ref (.atom .item))
def row : Cell := .object (.ref (.tuple [.word (.ref .key),.atom .item]))
def weights : Cell := .object (.atom .weights)
def loan : Cell := .object (.ref (.word (.ref .first)))

def invoke (k : Kind) (r : Cell := .vacant) : Cells :=
  match k with
  | .read => #[self,item_,r]
  | .weigh => #[self,row,weights,r]

def result (k : Kind) (br : Bool) := match k with
  | .read => number .bias
  | .weigh => if br then number .answer else .vacant

def response (k : Kind) (br : Bool) := invoke k (result k br)
def value (tag : Bool) := if tag then number .provided else .vacant
def request (tag := false) : Cells := #[self,value tag]
def initial (k : Kind) (tag := false) : Cells :=
  #[if k = .read then self else number .bias,value tag]

theorem start (x : Sample k b) :
    (env k b x).slots (invoke k) = args (receiver x.val.bias) k x.val.packet := by cases k <;> rfl

theorem status (x : Sample k (some b)) :
    (returns x.val.bias k x.val.packet).isSome = accepts k b := by
  cases k
  · rfl
  have eq : x.val.packet.data[0]?.isSome = b := x.property b rfl
  simp only [returns,accepts]
  cases h : x.val.packet.data[0]? <;> rw [h] at eq <;> exact eq

theorem returned (x : Sample k (some b)) :
    (env k (some b) x).slots (response k b) = args (receiver x.val.bias) k x.val.packet (returns x.val.bias k x.val.packet) := by
  cases k
  · rfl
  have eq : x.val.packet.data[0]?.isSome = b := x.property b rfl
  change (env .weigh (some b) x).slots (invoke .weigh (result .weigh b)) =
    args _ .weigh x.val.packet (x.val.packet.data[0]?.map _)
  cases e : x.val.packet.data[0]? <;> rw [e] at eq
  · cases eq; rfl
  · rename_i w
    cases eq
    change args _ .weigh _ (some (x.val.bias + x.val.packet.key * x.val.packet.data[0]?.getD 0)) = _
    rw [e]
    rfl

end Probe

end Vive.Core.Reference.Library.BorrowedCallback
