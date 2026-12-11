-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Table
import Vive.C.Sync.Native.Recipe
import Vive.C.Sync.Native.Simulation

/-! Answer one actual external call by executing its decoded native C primitive. The output pointer stages are restored into the suspended adapter. A recipe certificate checks only the symbol, modes and operands. Agreement of the provider’s own execution supplies the concrete reply, including allocation failures and compare-and-exchange results. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Mode Return Leaf Map Term)
open Scheduled (Note)
open Atomic (Heap Request Reply)
open Joined (Sends)

abbrev LiveHead := Head UInt64 Descriptor
abbrev TestHead := Head Term Nat

structure ReplyAt where
  value : Return UInt64 Descriptor
  note : Note
  after_ : Heap

def read (text : String) (q : Question UInt64 Descriptor) (alloc : Option UInt64) (h : Heap) : Option ReplyAt := do
  let req ← Atomic.decode q.symbol (Workers.unpack q.args) alloc
  guard (q.modes == Workers.modes req.op)
  let out ← Atomic.run text h req
  return ⟨⟨.ofBool out.reply.ok,Workers.pack (req.raw out.reply.output)⟩,⟨req,out.reply⟩,out.heap⟩

def Question.fits (q : Question Term Nat) (r : Recipe) :=
  q.symbol = r.leaf.symbol ∧ q.modes = r.mode ∧ q.args = r.leaf.slots

instance {q : Question Term Nat} : Decidable (q.fits r) := by unfold Question.fits; infer_instance

theorem roundtrip (q : Request) : Workers.unpack (Workers.pack q.args) = q.args := by cases q <;> rfl

theorem answered {q : Question Term Nat} {r : Recipe} {x : Keys} {h k : Heap}
    (fit : q.fits r) (lib : Atomic.Checked text) (alloc : (r.note x).call.allocation choice)
    (serves : Sends h (r.note x) k) :
    read text (Bind.question x.env.map q) choice h = some ⟨x.env.map.result r.leaf.returned,r.note x,k⟩ := by
  let n := r.note x
  let v := Bind.question x.env.map q
  have sym : v.symbol = n.call.op.symbol := by rw [r.primitive]; exact fit.1
  have params : v.modes = Workers.modes n.call.op := by rw [r.primitive]; exact fit.2.1
  have operands : Workers.unpack v.args = n.call.args := by
    change Workers.unpack (x.env.map.slots q.args) = _
    rw [fit.2.2,r.inputs,roundtrip]
  have response : (Atomic.run text h n.call).map (fun v => (v.reply,v.heap)) = some (n.reply,k) := by
    rw [lib.run]
    exact serves
  obtain ⟨t,ran,rep⟩ := Option.map_eq_some'.mp response
  obtain ⟨reply,after_⟩ := Prod.mk.inj rep
  have copies : x.env.map.result r.leaf.returned = ⟨.ofBool n.reply.ok,Workers.pack (n.call.raw n.reply.output)⟩ := by
    rw [Map.result,r.outputs]; rfl
  change read text v choice h = some ⟨_,n,k⟩
  unfold read
  rw [sym,operands,n.call.decoded alloc]
  simp [params,guard,ran,reply,after_,copies,pure]

end Vive.C.Sync.Native
