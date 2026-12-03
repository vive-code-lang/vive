-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Result

/-! For a checked public client, the finite raw attempt and the physical
    buffer payload determine its complete visible result, final
    memory and provider state. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider
open Dialogue (visible)
variable {oracle : Oracle σ} {op : Operation} {id : UInt64}

structure Ready (op : Operation) (oracle : Oracle σ) (id : UInt64) (item : Value) (m : Memory) (h : σ) : Prop where
  stable : ∀ m h out k, oracle (.external op.symbol) (op.raw id item false) m h out k →
    op.retry → out.ok = false → out.slots = op.raw id item false
  terminal : ∀ n out k, op.attempt oracle id item m h n out k → op.responds id item out

theorem Operation.answers_ready (a : op.answers oracle id item) : Ready op oracle id item m h where
  stable := by
    intro m h out k ran _ no
    simpa [Operation.responds,Operation.receive,no] using a _ _ _ _ ran
  terminal := by
    intro n out k t
    obtain ⟨_,_,_,reply⟩ := t.projection (π := fun _ => ()) fun _ _ _ _ _ _ => rfl
    exact a _ _ _ _ reply

private def staged (c : Client p q op) (x : Sample) (out : Effect) : Sample :=
  {x with item := op.receive x.item out,mem := out.mem,saved := (world x).slots c.start.out}

private theorem attempt_eq (x : Sample) (op : Operation) :
    op.spec.attempt (world x) oracle = op.attempt oracle x.key x.item x.mem := by
  unfold Transfer.Spec.attempt Operation.spec Operation.attempt
  simp only [raw_eq]; rfl

def Returned (p : Checked) (q : CheckedProc) (op : Operation) (oracle : Oracle σ) (policy : RunPolicy)
    (id : UInt64) (item : Value) (m : Memory) (h : σ) (stop : Machine.Stop) (mem : Memory) (k : σ) :=
  ∃ raw, Execution p policy oracle (Machine.frame q (op.args id item)) [] m h raw mem k ∧ visible q.decl.args.length raw = stop

theorem Client.effects (c : Client p q op) (ready : Ready op oracle id item m h) :
    Returned p q op oracle policy id item m h result mem k ↔
      ∃ n out, op.attempt oracle id item m h n out k ∧
        result = op.outcome id (op.receive item out) out.ok ∧ mem = op.memory out := by
  let x : Sample := {key := id,item,policy,mem := m}
  let after := staged c x
  have stable : op.spec.stutters (world x) oracle := by
    simp only [Transfer.Spec.stutters,Operation.spec,raw_eq]
    exact ready.stable
  have replies : c.replies x after oracle h := by
    intro n out k t
    rw [attempt_eq] at t
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [Operation.spec,raw_eq]
    exact ready.terminal _ _ _ t
  have run := c.runs (stop := result) (mem := mem) (k := k) stable replies
  have final (out : Effect) : (world (after out)).memory (op.spec.after out.ok).final = op.memory out :=
    memory_eq _ _ _ rfl
  have input : Adapter.entry world q op.spec.inputs x = Machine.frame q (op.args id item) := by
    unfold Adapter.entry Operation.spec
    rw [args_eq]
  rw [input] at run
  simp only [attempt_eq,outcome_eq,final] at run
  exact run

/-- Select the terminal raw response before interpreting the reply.
    The postcondition needs its layout only for that response. -/
theorem Client.receipt (c : Client p q op)
    (retry : ∀ m h out k, oracle (.external op.symbol) (op.raw id item false) m h out k →
      op.retry → out.ok = false → out.slots = op.raw id item false)
    (run : Returned p q op oracle policy id item m h result mem k) :
    ∃ n out mid, op.attempt oracle id item m h n out mid ∧
      (∃ f stop, Execution p policy oracle f [] out.mem mid stop mem k) ∧
      (op.responds id item out → result = op.outcome id (op.receive item out) out.ok ∧ mem = op.memory out ∧ k = mid) := by
  obtain ⟨stop,ran,rfl⟩ := run
  let x : Sample := {key := id,item,policy,mem := m}
  have input : Adapter.entry world q op.spec.inputs x = Machine.frame q (op.args id item) := by
    unfold Adapter.entry Operation.spec
    rw [args_eq]
  have stable : op.spec.stutters (world x) oracle := by
    simp only [Transfer.Spec.stutters,Operation.spec,raw_eq]
    exact retry
  rw [←input] at ran
  obtain ⟨n,out,mid,t,tail⟩ := (c.calls x stable).mp ran
  have issued := t
  rw [attempt_eq] at issued
  refine ⟨n,out,mid,issued,⟨_,_,tail⟩,?_⟩
  intro reply
  let y := staged c x out
  have received : c.received x y out := by
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [Operation.spec,raw_eq]
    exact reply
  obtain ⟨raw,seen,after⟩ := c.answer t received
  obtain ⟨rfl,rfl,rfl⟩ := (after ..).mp tail
  rw [outcome_eq] at seen
  exact ⟨seen,memory_eq _ _ _ rfl,rfl⟩

end Vive.Core.Reference.Library.SharedCell
