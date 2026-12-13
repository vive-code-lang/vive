-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Producer.Model
import Vive.Core.Reference.Library.WordDeque.Insert.Reader
import Vive.Core.Reference.Library.Adapter.Projection

/-! A pending resize owns the current sequence, quota and any unspent
    seed. Ordinary offers, earlier clones and the last move differ in
    the quota they accept and in which original value they transfer. -/
namespace Vive.Core.Reference.Library.WordDeque.Producer
open Adapter
open Collection.Producer (Opening)

/-- The request word is the remaining quota, and the offered item is
    independent of the seed retained by the resize. -/
structure Pending extends Input where
  seed : Value
abbrev Pending.left (r : Pending) := r.a
inductive Step where | put | clone | last
  deriving DecidableEq

abbrev push := Insert.Operation.push .back
namespace Step
def enabled (n : UInt64) : Step → Bool
  | .put => n != 0 | .clone => decide (1 < n) | .last => n == 1
def offered (k : Step) (r : Pending) : Input := {r.toOffer with item := if k = .last then r.seed else r.item}
def attempt (k : Step) (r : Pending) := push.result (k.offered r)
def role (k : Step) (r : Pending) (v : Ring Value) (left : UInt64) :=
  Opening.role (k != .put) v.owner r.seed left
def args (k : Step) (r : Pending) : Slots :=
  let edit := some (k.role r r.deq r.left)
  if k = .last then #[edit,none] else #[edit,some r.item,none]
def out (k : Step) (r : Pending) : Slots :=
  let v := (k.attempt r).deq
  if k = .last then #[none,some v.owner] else #[some (k.role r v (r.left-1)),none,word (r.left-1)]
def spec (k : Step) (r : Pending) : Call :=
  let o := k.attempt r
  let yes := k.enabled r.left && o.ok
  ⟨k.args r,r.mem,r.policy,0,yes,if yes then k.out r else k.args r,if k.enabled r.left then o.mem else r.mem⟩

theorem progressed (k : Step) (r : Pending) (yes : (k.spec r).ok) :
    (k.attempt r).deq.Valid ∧ (k.attempt r).deq.items = r.deq.items ++ [(k.offered r).item] := by
  have grant : (k.attempt r).ok := (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨_,valid,_,items⟩ := push.added (k.offered r) grant
  refine ⟨valid,?_⟩
  change _ = r.deq.items.insertIdx r.deq.items.length _ at items
  rw [List.insertIdx_length_self] at items; exact items

theorem accepts (k : Step) (r : Pending) (yes : k.enabled r.left)
    (room : r.deq.len + r.left.toNat ≤ r.deq.cap) :
    (k.spec r).ok ∧ (k.spec r).final = r.mem ∧ (k.attempt r).deq.cap = r.deq.cap ∧
      (k.attempt r).deq.len + (r.left-1).toNat = r.deq.len + r.left.toNat := by
  have pos : 1 ≤ r.left.toNat := by
    apply Nat.pos_of_ne_zero; intro no
    have empty : r.left = 0 := UInt64.toNat_inj.mp no
    rw [empty] at yes
    cases k <;> contradiction
  have fits : r.deq.len < r.deq.cap := by omega
  have h : (k.offered r).deq = r.deq := rfl
  have fresh : Reserve.room (k.offered r).toRequest = Reserve.stay (k.offered r).toRequest true := by
    simp [Reserve.room,Reserve.full,h,Nat.not_le.mpr fits]
  have ok : push.accepted (k.offered r) := ⟨Nat.le_refl _,by rw [fresh]; rfl⟩
  have grant := (push.ok _).mpr ok
  refine ⟨?_,?_,?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨yes,grant⟩
  · simp [spec,yes,attempt,Insert.Operation.result,ok.1,fresh,Reserve.stay]
    rfl
  · rw [attempt,push.published ok,Insert.Operation.output,Ring.insert_cap,Insert.Operation.basis,
        Ring.expand_cap,Insert.current,fresh]; exact congrArg Ring.cap h
  · have len : (k.attempt r).deq.len = r.deq.len+1 := by rw [attempt,(push.added _ grant).2.2.1,h]
    rw [len,UInt64.toNat_sub_of_le r.left 1 (UInt64.le_iff_toNat_le.mpr pos)]
    change r.deq.len+1+(r.left.toNat-1)=_; omega
end Step

namespace Push
def layout := Raw.scalar 2 false [1]
def action (r : Input) : Call :=
  let o := push.result r
  let args := #[some r.deq.owner,some r.item]
  ⟨args,r.mem,r.policy,0,o.ok,if o.ok then #[some o.deq.owner,none] else args,o.mem⟩
theorem projected (r : Input) : layout.spec push.spec r = action r := by
  simp only [Layout.spec,Function.comp_apply,Insert.Operation.spec,action,Insert.Operation.push_count]
  cases h : (push.result r).ok
  · rw [(push.denied r h).1]; rfl
  · rfl

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation action p q) := do
  let c ← (Insert.cases_ (α:=Value) p push).project? layout q
  return ⟨c.cost,fun r => by simpa only [projected] using c.executes r⟩
end Push
end Vive.Core.Reference.Library.WordDeque.Producer
