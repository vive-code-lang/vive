-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window
import Vive.Core.Reference.Destruction.Inventory

/-! A successful word-owner creation receives the next fresh identity.
    The trace determines the serial number and the memory presented
    to each allocation request, including after earlier releases. -/
namespace Vive.Core.Reference.Library.Collection

namespace Issue
variable {c : Contract} {b : Branch c}
theorem requested (policy : RunPolicy) (m : Memory) (n : Nat) :
    (Reference.request policy m n).2.owners=m.owners := by unfold Reference.request; split <;> rfl
private theorem release (v : Value) (m : Memory) : (Reference.release v m).owners=m.owners := by
  obtain ⟨i,h⟩ := Destruction.inventory_exists v
  rw [Destruction.release_inventory h]; rfl
def count : Action → Nat | .request d ok => d.stamp ok | _ => 0
def total (trace : List Action) := (trace.map count).sum
theorem action (r : Input) (m : Memory) (v : Action) : (v.apply r m).owners=m.owners+count v := by
  cases v with
  | write w => rfl
  | drop t => exact release _ _
  | free s => rfl
  | request d b => cases b <;> simp [Action.apply,Demand.paid,Demand.ask,requested,count,Demand.stamp]
theorem issued (r : Input) (trace : List Action) (m : Memory) :
    (trace.foldl (Action.apply r) m).owners=m.owners+total trace := by
  induction trace generalizing m with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons,ih,action]; simp [total,Nat.add_assoc]

def mark (before : List Action) (d : Demand) : Term := .atom (.acquired d (total before))
def perform (d : Demand) (r : Input) (m : Memory) (slots : Slots) (dst : Nat) : Reference.Effect :=
  let ok := (d.ask r m).1
  ⟨ok,if ok then slots.set! dst (some (d.build r m.owners)) else slots,d.paid r m ok⟩
def Conducts (b : Branch c) (d : Demand) (op : Op) (dst : Nat) (f : Frame) :=
  ∀ x : Given b, ∀ mem, runOp x.val.policy ((world b x).slots f) mem op =
    .ok (perform d x.val mem ((world b x).slots f) dst)

private def out (f : Frame) (dst : Nat) (events : List Action) (d : Demand) (ok : Bool) :=
  if ok then f.set! dst (mark events d).symbol else f
private theorem recorded (x : Given b) (events : List Action) (d : Demand) (m : Memory)
    (h : m.owners=x.val.mem.owners+total events) :
    (world b x).value (mark events d).symbol=some (d.build x.val m.owners) := by rw [h]; rfl

theorem applied (x : Given b) (ready : Conducts b d op dst f)
    (allowed : Question.test x.val (.admit (b.out.trace.take i) d)=ok)
    (next_ : b.out.trace[i]?=some (.request d ok)) :
    runOp x.val.policy ((world b x).slots f) ((world b x).memory i) op=.ok
      ⟨ok,(world b x).slots (out f dst (b.out.trace.take i) d ok),(world b x).memory (i+1)⟩ := by
  let m := (world b x).memory i
  have serial : m.owners=x.val.mem.owners+total (b.out.trace.take i) := issued ..
  have mark_ := recorded x (b.out.trace.take i) d m serial
  change (d.ask x.val ((world b x).memory i)).1=ok at allowed
  rw [ready x,perform,allowed,follow x next_]
  cases ok
  · rfl
  · simp only [out,↓reduceIte,Adapter.Env.put,mark_]; rfl

def inspect? (b : Branch c) (d : Demand) (op : Op) (dst : Nat) (f : Frame) (i : Nat)
    (ready : Conducts b d op dst f) : Option (Adapter.Effect (world b) op f i) := do
  let before := b.out.trace.take i
  let ⟨ok,h⟩ ← ask b (.admit before d)
  if next_ : b.out.trace[i]?=some (.request d ok) then
    return ⟨ok,out f dst before d ok,i+1,fun x => applied x ready (h x) next_⟩
  none
end Issue

end Vive.Core.Reference.Library.Collection
