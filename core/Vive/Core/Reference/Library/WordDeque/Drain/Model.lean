-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Model
import Vive.Core.Reference.Library.WordDeque.Drain.Bounds
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! The public constructor and finish operation transfer custody
    through a tagged result. The two endpoint operations edit the
    same owner and transfer one resident. Release consumes the backing. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

def interval (r : Request α) : Window := ⟨r.a.toNat,r.b.toNat⟩
def created (r : Request α) := Cursor.create r.deq (interval r)
def permits (r : Request α) := (interval r).Valid r.deq
instance (r : Request α) : Decidable (permits r) :=
  decidable_of_iff ((interval r).first ≤ (interval r).stop ∧ (interval r).stop ≤ r.deq.len)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.order,h.bound⟩⟩

theorem valid {r : Request α} (h : permits r) : (created r).Valid := Cursor.create_valid r.valid h
def choice (good : Bool) (receiver : Value) := some (Value.record [.word (if good then 0 else 1),receiver])
def startInput (r : Request α) := #[some r.deq.owner,word r.a,word r.b,none]
def startOut (r : Request α) :=
  #[none,word r.a,word r.b,if permits r then choice true (created r).owner else choice false r.deq.owner]
def start (r : Request α) : Call := ⟨startInput r,r.mem,r.policy,0,true,startOut r,r.mem⟩

def view (d : Cursor α) := Value.reference d.owner
def length (r : Context α) : Call :=
  ⟨#[some (view r.d),none,none],r.mem,r.policy,0,true,#[some (view r.d),word 0,word r.d.left.toUInt64],r.mem⟩

def advanceRaw (s : Side) (r : Context α) : Call :=
  let got := r.d.observed s
  ⟨#[some r.d.owner,none],r.mem,r.policy,0,got.isSome,#[some (r.d.next s).owner,got.map Resident.value],r.mem⟩
def advance (s : Side) (f : Option Collection.Dense.Edit.Format) : Context α → Call :=
  match f with | none => advanceRaw s | some form => form.returned ∘ advanceRaw s

def releaseCost (d : Cursor α) := d.left + if d.width=0 then 0 else min d.selected.first d.excess
def settled (r : Context α) := Resident.settle r.d.remaining r.mem
def releaseMem (r : Context α) := Reference.release r.d.finish.owner (settled r)
theorem release_word (r : Context) : releaseMem r = r.d.v.disposed r.mem := by
  simp only [releaseMem,settled,Resident.settle_words,Ring.release,Ring.disposed,r.valid.result.2.2]

def closeResult (d : Cursor α) := if d.active then choice false d.owner else choice true d.finish.owner
def finish (r : Context α) : Call := ⟨#[some r.d.owner,none],r.mem,r.policy,r.d.cost,true,#[none,closeResult r.d],r.mem⟩
def discard (r : Context α) : Call :=
  ⟨#[some r.d.owner,none,none],r.mem,r.policy,releaseCost r.d,true,#[none,word 0,word 0],releaseMem r⟩

end Drain

end Vive.Core.Reference.Library.WordDeque
