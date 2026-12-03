-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Client
import Vive.Core.Reference.Library.Dialogue.ABI

/-! The issued C provider declaration fixes the retained key, mode
    and input descriptors. Only successful lock and close expose a
    fresh result descriptor, whose contents come from the bank. -/
namespace Vive.Core.Reference.Library.SharedCell

def Operation.profile : Operation → Dialogue.Replies
  | .lock _ => ⟨#[.keep 0,.keep 1,.value],#[.keep 0,.keep 1,.vacant]⟩
  | .unlock => ⟨#[.keep 0,.vacant],#[.keep 0,.keep 1]⟩
  | .close => ⟨#[.keep 0,.value],#[.keep 0,.vacant]⟩
  | .retain | .release => .uniform #[.keep 0]

def Operation.receives : Operation → Option Nat
  | .lock _ => some 2
  | .close => some 1
  | _ => none

def Operation.filled (op : Operation) (out : Effect) :=
  ∀ i, op.receives = some i → out.ok → ∃ v, out.slots[i]! = some (full v)

variable {op : Operation} {id : UInt64} {out : Effect}

theorem received_eq (at_ : op.receives = some i) (ok : out.ok)
    (got : out.slots[i]! = some (full v)) : op.receive before out = v := by
  cases op <;> cases at_ <;> simp [Operation.receive,ok,got,payload,full] <;> rfl

private theorem delivered (valid : op.filled out) (at_ : op.receives = some i) (ok : out.ok) :
    out.slots[i]! = some (full (op.receive before out)) := by
  obtain ⟨item,got⟩ := valid _ at_ ok
  rw [received_eq at_ ok got,got]

private theorem shape (abi : Dialogue.abi d = op.profile)
    (pub : Dialogue.Published d args ok slots) :
    slots.size = (op.profile.on ok).size ∧ (op.profile.on ok).holds args slots := by
  rw [←abi]
  refine ⟨?_,pub.layout⟩
  obtain ⟨_,_,rfl⟩ := pub
  cases ok <;> simp [Dialogue.abi,Dialogue.layout,Dialogue.Replies.on,Provider.commit]

private theorem eq_slots {a b : Slots} (size : a.size = b.size)
    (fields : ∀ i < b.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext size
  intro i lt rt
  simpa only [getElem!_pos a i lt,getElem!_pos b i rt] using fields i rt

theorem responds (abi : Dialogue.abi d = op.profile)
    (pub : Dialogue.Published d (op.raw id item false) out.ok out.slots)
    (valid : op.filled out) : op.responds id item out := by
  obtain ⟨size,values⟩ := shape abi pub
  unfold Operation.responds
  have count : (op.profile.on out.ok).size = (op.raw id (op.receive item out) out.ok).size := by
    cases op <;> cases out.ok <;> rfl
  apply eq_slots (size.trans count)
  have read (i) (h : op.receives = some i) (ok : out.ok) := delivered (before := item) valid h ok
  rcases out with ⟨ok,slots,mem⟩
  intro i lt
  have at_ := values i (count.symm ▸ lt)
  have upper : i ≤ 2 := by cases op <;> simp [Operation.raw] at lt <;> omega
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  all_goals cases op <;> cases ok
  all_goals first
    | exact at_
    | exact read 1 rfl rfl
    | exact read 2 rfl rfl
    | simp [Operation.raw] at lt

end Vive.Core.Reference.Library.SharedCell
