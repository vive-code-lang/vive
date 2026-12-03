-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Port

/-! The public lock changes a ready cell to held and returns its actual
    value. Unlock stores its payload in the held cell. Close recovers
    the final payload and removes the cell. Each refusal leaves custody
    alone. These facts follow from the raw shared-bank transport law. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider.Shared (Bank Posting install takeStep)
variable {op : Operation} {id : UInt64} {before after : Bank} {out : Effect}

def Resident (bank : Bank) (id : UInt64) :=
  ∀ ty desc, bank id = .ready ty desc → ∃ value, desc = full value

/-- Only the receiving paths require a resident shape. -/
def Available (op : Operation) (bank : Bank) (id : UInt64) := op.receives.isSome → Resident bank id

def Operation.change (op : Operation) (ty : Ty) (id : UInt64) (item : Value) (ok : Bool)
    (before after : Bank) :=
  if ok then match op with
    | .lock _ => before id = .ready ty (full item) ∧ after = install before id (.held ty)
    | .unlock => before id = .held ty ∧ after = install before id (.ready ty (full item))
    | .close => before id = .ready ty (full item) ∧ after = install before id .closed
    | .retain | .release => after = before
  else after = before

theorem descriptor (close : Bool)
    (moved : (Posting.mk id (if close then .close else .acquire) ty none got).moves before after) :
    ∃ item, before id = .ready ty item ∧ after = install before id (if close then .closed else .held ty) ∧
      got = some item := by
  obtain ⟨next,step,rfl⟩ := moved
  cases old : before id with
  | ready t value =>
    cases close <;> simp [old,takeStep] at step
    all_goals obtain ⟨rfl,rfl,rfl⟩ := step
    all_goals exact ⟨_,rfl,rfl,rfl⟩
  | closed | held _ => cases close <;> simp [old,takeStep] at step

private theorem receive (close : Bool) (valid : Resident before id)
    (moved : (Posting.mk id (if close then .close else .acquire) ty none got).moves before after) :
    ∃ item, before id = .ready ty (full item) ∧ after = install before id (if close then .closed else .held ty) ∧
      got = some (full item) := by
  obtain ⟨val,old,after,got⟩ := descriptor close moved
  obtain ⟨item,rfl⟩ := valid _ _ old
  exact ⟨item,old,after,got⟩

private theorem send (moved : (Posting.mk id .release ty (some (full item)) got).moves before after) :
    before id = .held ty ∧ after = install before id (.ready ty (full item)) := by
  obtain ⟨next,step,rfl⟩ := moved
  cases old : before id <;> simp [old,takeStep] at step
  obtain ⟨rfl,rfl,_⟩ := step
  exact ⟨rfl,rfl⟩

theorem Operation.transported (valid : Available op before id) (move : op.transfers ty id item out before after) :
    op.filled out ∧ op.change ty id (op.receive item out) out.ok before after := by
  unfold transfers at move
  unfold change
  by_cases ok : out.ok
  rotate_left
  · exact ⟨fun _ _ pos => (ok pos).elim,by simpa [ok] using move⟩
  simp only [ok,if_true] at move ⊢
  cases op with
  | lock wait =>
    obtain ⟨v,old,new_,got⟩ := SharedCell.receive false (valid rfl) (got := out.slots[2]!) move
    refine ⟨fun _ hit _ => by cases hit; exact ⟨v,got⟩,?_,new_⟩
    rw [received_eq (op := .lock wait) rfl ok got]
    exact old
  | close =>
    obtain ⟨v,old,new_,got⟩ := SharedCell.receive true (valid rfl) (got := out.slots[1]!) move
    refine ⟨fun _ hit _ => by cases hit; exact ⟨v,got⟩,?_,new_⟩
    rw [received_eq (op := .close) rfl ok got]
    exact old
  | unlock =>
    refine ⟨(fun _ hit _ => by cases hit),?_⟩
    simpa [Operation.receive,ok] using send (got := out.slots[1]!) move
  | retain | release => exact ⟨(fun _ hit _ => by cases hit),move⟩

variable {c : Binding p q op} {bank : σ → Bank}

theorem Supply.transition (s : Supply c oracle bank id item) (initial : Available op (bank h) id)
    (t : op.attempt oracle id item m h n out k) :
    op.responds id item out ∧ op.change c.element id (op.receive item out) out.ok (bank h) (bank k) := by
  obtain ⟨mid,state,same,reply⟩ := t.projection (π := bank) (by
    intro m h out k pending no
    have gone := s.send _ _ _ _ pending
    simpa [Provider.Shared.accepts,no] using gone)
  have move := c.transport (s.send _ _ _ _ reply)
  rw [same] at move
  obtain ⟨supplied,action⟩ := Operation.transported initial move
  exact ⟨responds c.profile (s.publish _ _ _ _ reply) supplied,action⟩

theorem Supply.ready (s : Supply c oracle bank id item) (initial : Available op (bank h) id) :
    Ready op oracle id item m h where
  stable := by
    intro m state out k reply _ no
    have full_ : op.filled out := fun _ _ ok => by simp [no] at ok
    have raw := responds c.profile (s.publish _ _ _ _ reply) full_
    simpa [Operation.responds,Operation.receive,no] using raw
  terminal := fun _ _ _ run => (s.transition initial run).1

/-- A finite public execution iff a finite attempt took its declared
    terminal edge. The result and bank use the same payload. -/
theorem Binding.returns (s : Supply c oracle bank id item) (initial : Available op (bank h) id) :
    Returned p q op oracle policy id item m h stop mem k ↔
      ∃ n out, op.attempt oracle id item m h n out k ∧
        op.change c.element id (op.receive item out) out.ok (bank h) (bank k) ∧
        stop = op.outcome id (op.receive item out) out.ok ∧ mem = op.memory out := by
  rw [Client.effects c.body (s.ready initial)]
  exact exists_congr fun _ => exists_congr fun _ => ⟨fun ⟨t,rest⟩ => ⟨t,(s.transition initial t).2,rest⟩,
    fun ⟨t,_,r⟩ => ⟨t,r⟩⟩

end Vive.Core.Reference.Library.SharedCell
