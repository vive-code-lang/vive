-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Access.Provider

/-! The two authored Surface byte visitors. The serial callback adds
    its logical key and may refuse after storing. The visitor shipped
    with the host traversal adds the low four bits of the key. -/
namespace Vive.Core.Reference.Library.Bytes.Visitor
open Access

inductive Kind where | serial | bridge
  deriving DecidableEq, Repr

structure Request (k : Kind) where
  policy : RunPolicy
  mem : Memory
  view : ByteView
  logical : UInt64
  stop : UInt64
  refuse : Bool
  external : view.external
  domain : k = .serial → logical ≤ 63 ∧ stop ≤ 63

namespace Request
variable {k : Kind} (x : Request k)

def delta := if k = .serial then x.logical else x.logical &&& 15
def prior := (byte x.mem x.view 0).toUInt64
def plus := x.prior + x.delta
def next := x.plus + 1
def probe : Probe := ⟨x.policy,x.mem,x.view,0,x.next⟩
def avoid := decide (k = .serial) && x.refuse && (x.logical == x.stop)

def answer : Answer :=
  if x.view.length = 0 then ⟨false,11,x.mem⟩
  else if x.next > 255 then ⟨false,7,x.mem⟩
  else if x.avoid then ⟨false,19,x.probe.after⟩
  else ⟨true,x.next,x.probe.after⟩

def slots (tag result : Option Value) : Slots :=
  match k with
  | .serial => #[Bytes.view x.view,word x.logical,word x.stop,word (if x.refuse then 1 else 0),tag,result]
  | .bridge => #[Bytes.view x.view,word x.logical,tag,result]

def out := x.slots (word (if x.answer.success then 0 else 1)) (word x.answer.value)
def args := x.slots none none

def call : Adapter.Call := ⟨x.args,x.mem,x.policy,0,true,x.out,x.answer.final⟩

theorem delta_bound : x.delta ≤ 63 := by
  unfold delta
  split
  · rename_i serial
    exact (x.domain serial).1
  · exact UInt64.le_trans UInt64.and_le_right (by decide)

theorem sum : x.plus.toNat = x.prior.toNat + x.delta.toNat ∧ x.plus.toNat ≤ 318 := by
  have h : x.prior.toNat ≤ 255 := UInt64.le_iff_toNat_le.mp (byte_fits _)
  have j : x.delta.toNat ≤ 63 := UInt64.le_iff_toNat_le.mp x.delta_bound
  rw [plus,UInt64.toNat_add]
  omega

theorem increment : x.next.toNat = (byte x.mem x.view 0).toNat + x.delta.toNat + 1 ∧ x.next.toNat ≤ 319 := by
  obtain ⟨total,bound⟩ := x.sum
  rw [next,UInt64.toNat_add,UInt64.toNat_one,total] at *
  simp [prior] at *
  omega

theorem refused_empty (empty : x.view.length = 0) : x.answer = ⟨false,11,x.mem⟩ := by simp [answer,empty]

theorem refused_width (room : 0 < x.view.length) (wide : x.next > 255) : x.answer = ⟨false,7,x.mem⟩ := by
  simp [answer,Nat.ne_of_gt room,wide]

theorem written (room : 0 < x.view.length) (fits : x.next ≤ 255) :
    x.answer = ⟨!x.avoid,if x.avoid then 19 else x.next,write x.mem x.view 0 x.next.toUInt8⟩ := by
  simp only [answer,Nat.ne_of_gt room,UInt64.not_lt.mpr fits,↓reduceIte]
  cases x.avoid <;> rfl

theorem edited (room : 0 < x.view.length) (fits : x.next ≤ 255) (backed : Interleaving.valid x.mem x.view) :
    Edited x.view x.mem x.answer.final (fun i => if i = 0 then x.next.toUInt8 else byte x.mem x.view i) := by
  rw [x.written room fits]
  exact (Edited.same ..).write backed room _ x.external

end Request

abbrev Certificate (p : Checked) (q : CheckedProc) (k : Kind) := Adapter.Implementation (@Request.call k) p q

/-- For every input in the declared scalar domains, the Surface worker
    returns its typed result in the two result words. Its final memory
    includes a successful store even when the result is Err(19). -/
theorem Certificate.exec (proof : Certificate p q k) (x : Request k) (enough : proof.cost.fixed ≤ fuel) :
    Returns p x.policy fuel (Machine.frame q x.args) x.mem true x.out x.answer.final :=
  (proof.executes x).extend enough

end Vive.Core.Reference.Library.Bytes.Visitor
