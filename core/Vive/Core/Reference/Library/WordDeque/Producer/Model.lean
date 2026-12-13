-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Worker
import Vive.Core.Reference.Library.Collection.Producer.Opening

/-! Producer opening either settles the suffix or reserves the entire
    requested growth before publishing the original ring and a quota. -/
namespace Vive.Core.Reference.Library.WordDeque.Producer
open Collection.Producer (Opening)
open Adapter

abbrev Input := Offer Value

def growing (r : Input) := decide (r.deq.len < r.a.toNat)
def prepared (r : Input) := if growing r then Resize.reserve r else Resize.prefixState r
def opening (r : Input) : Opening :=
  let o := prepared r
  ⟨r.deq.owner,r.item,r.a,r.policy,r.mem,Resize.excess r,
    ⟨o.ok,o.deq.owner,(Resize.need r).toUInt64,o.mem⟩⟩
def spec := Opening.spec opening

theorem reserved (r : Input) (yes : (prepared r).ok) :
    let v := (prepared r).deq
    v.Valid ∧ v.items = r.deq.items.take r.a.toNat ∧ v.len + (opening r).reply.left.toNat = r.a.toNat ∧
      r.a.toNat ≤ v.cap := by
  have count : (opening r).reply.left.toNat = Resize.need r := Resize.needed r
  dsimp only
  rw [count]
  by_cases inc : growing r
  · have long : r.deq.len < r.a.toNat := of_decide_eq_true inc
    rw [prepared,if_pos inc] at yes ⊢
    have old := Resize.before r
    have eq : (Resize.reserve r).deq.len = r.deq.len := congrArg List.length old
    have fits := Resize.enough yes
    rw [List.take_of_length_le (Nat.le_of_lt long),eq]
    exact ⟨(Reserve.preserves _ _).valid,old,by unfold Resize.need Resize.target; omega,
      by unfold Resize.need Resize.target at fits; omega⟩
  · have short : r.a.toNat ≤ r.deq.len := Nat.le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr inc))
    rw [prepared,if_neg inc]
    change (r.deq.retain r.a.toNat).Valid ∧ _ ∧ (r.deq.retain r.a.toNat).len + _ = _ ∧ _ ≤ r.deq.cap
    exact ⟨r.valid.retain _,rfl,by simp only [Ring.prefix_len,Resize.need,Resize.target]; omega,
      Nat.le_trans short r.valid.bound⟩

theorem refused (r : Input) (no : (prepared r).ok = false) :
    (prepared r).deq = r.deq ∧ (prepared r).mem.held = r.mem.held := by
  unfold prepared at no ⊢
  split at no
  · rename_i h; rw [if_pos h]; exact (Reserve.preserves _ _).refusal no
  · contradiction

namespace Open
inductive Path where | cut | grow (ok : Bool)
  deriving DecidableEq
def Path.grows : Path → Bool | .cut => false | .grow _ => true
def Path.ok : Path → Bool | .cut => true | .grow b => b
def classify (r : Input) := if growing r then Path.grow (prepared r).ok else .cut
abbrev Ready := Sample classify
theorem grows (x : Ready t) : growing x.val = t.grows := by
  obtain ⟨r,rfl⟩ := x; unfold classify; split <;> simp_all [Path.grows]
theorem accepted (x : Ready t) : (prepared x.val).ok = t.ok := by
  obtain ⟨r,rfl⟩ := x; unfold classify
  split
  · rfl
  · rename_i no; simp [prepared,no,Resize.prefixState,Path.ok]
theorem truncated (x : Ready .cut) : prepared x.val = Resize.Kind.cut.result x.val := by
  rw [prepared,grows x,Resize.truncate]; rfl
theorem grew (x : Ready (.grow b)) : prepared x.val = Resize.reserve x.val := by
  rw [prepared,grows x]; rfl

inductive Mark where | len | cap | head | target | need
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def values (x : Ready t) : Env Mark Bool where
  scalar
    | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64 | .head => x.val.deq.head.toUInt64
    | .target => x.val.a | .need => (Resize.need x.val).toUInt64
  object b := if b then (prepared x.val).deq.owner else x.val.deq.image.storage
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (prepared x.val).mem
  units := Resize.excess x.val
abbrev env (t : Path) := World.structured (values (t:=t))
def source : Slot := .object (.tuple [.atom false,.word (.ref .head)])
def dest (ok : Bool) : Slot := if ok then .object (.atom true) else source
def target : Slot := .word (.ref .target)
def quota (t : Path) : Number Mark := if t.grows then .ref .need else .lit 0
def pending (t : Path) : Slot := .object (.tuple [.atom true,.word (quota t)])
def args : Frame := #[source,target,.vacant,.vacant]
def pattern (t : Path) : Pattern Mark (Payload Mark Bool) where
  args := args
  ok := t.ok
  out := if t.ok then #[.vacant,target,pending t,.word (quota t)] else args
  final := 1
theorem meaning (t : Path) (x : Ready t) : (pattern t).eval (env t x) = spec false x.val := by
  simp only [spec,Opening.spec,Opening.call,Opening.after,opening,accepted x]
  cases t with
  | cut =>
    have short : x.val.a.toNat ≤ x.val.deq.len := Nat.le_of_not_gt (of_decide_eq_false (grows x))
    rw [show Resize.need x.val = 0 from Nat.sub_eq_zero_of_le short]
    rfl
  | grow b => cases b <;> rfl

end Open
end Vive.Core.Reference.Library.WordDeque.Producer
