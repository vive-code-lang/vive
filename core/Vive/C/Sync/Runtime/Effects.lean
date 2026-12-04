-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Machine
import Vive.C.Sync.Atomic.Profile

/-! Classify a completed interpretation of a raw host operation. The classification retains the native request and reply, physical post-state, proof of defined inputs and the equality to the parsed provider’s execution. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory Effect Value)
variable {h k : State} {s : Installed text}

theorem unique {op : Atomic.Op} : Shared.named op.symbol = none := by
  cases op <;> try decide
  case modify u => cases u <;> decide

theorem atomic_eq {op : Atomic.Op} : perform s e op.symbol xs m h =
    match Atomic.operands op xs e.key with
    | some q => atomic s.atom h q m
    | none => .error "expected atomic operands" := by
  simp [perform,unique,Atomic.decode]
  cases Atomic.operands op xs e.key <;> rfl

theorem shared_eq {op : Shared.Op} : perform s e op.symbol xs m h =
    match Shared.decode e op xs with
    | some q => shared s.shared h q m
    | none => .error "expected shared-cell operands" := by
  simp [perform]
  cases Shared.decode e op xs <;> rfl

theorem posted {lib : Atomic.Checked text} (ran : atomic lib h q m = .ok (reply,k)) :
    ∃ out valid, Atomic.Ready h.words q ∧ Atomic.run text h.words q = some out ∧
      reply = some (q.response out.reply m) ∧ k = h.post q out valid := by
  unfold atomic at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  cases ran
  exact ⟨_,_,by assumption,(lib.run _ _).trans (by assumption),rfl,rfl⟩

theorem shared_step {lib : Shared.Checked text} (ran : shared lib h q m = .ok (reply,k)) :
    ∃ out valid, Shared.Ready h.heap q ∧ Shared.run text h.heap q = some out ∧
      q.effect m out.reply = reply ∧ k = h.update q out valid := by
  unfold shared at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  cases ran
  exact ⟨_,_,by assumption,(lib.run _ _).trans (by assumption),rfl,rfl⟩

theorem issued {op : Shared.Op} (ran : perform s e op.symbol xs m h = .ok (reply,k)) :
    ∃ q out valid, Shared.decode e op xs = some q ∧ Shared.Transition h.heap q out ∧
      q.effect m out.reply = reply ∧ k = h.update q out valid := by
  rw [shared_eq] at ran
  split at ran <;> try contradiction
  obtain ⟨out,valid,ready,run_,v,rfl⟩ := shared_step ran
  exact ⟨_,out,valid,by assumption,s.shared.step h.valid ready run_,v,rfl⟩

theorem invoked {op : Atomic.Op} (ran : perform s e op.symbol xs m h = .ok (reply,k)) :
    ∃ q out valid, Atomic.operands op xs e.key = some q ∧ Atomic.Ready h.words q ∧
      Atomic.run text h.words q = some out ∧ reply = some (q.response out.reply m) ∧ k = h.post q out valid := by
  rw [atomic_eq] at ran
  split at ran <;> try contradiction
  obtain ⟨out,valid,ready,run_,v,rfl⟩ := posted ran
  exact ⟨_,out,valid,by assumption,ready,run_,v,rfl⟩

theorem recognized (ran : perform s e symbol xs m h = .ok v) :
    (∃ op : Shared.Op, symbol = op.symbol) ∨ (∃ op : Atomic.Op, symbol = op.symbol) := by
  unfold perform at ran
  split at ran
  · rename_i op eq
    have ok : (op.symbol == symbol) = true := List.find?_some (p := fun x : Shared.Op => x.symbol == symbol) eq
    exact .inl ⟨op,(beq_iff_eq.mp ok).symm⟩
  · split at ran <;> try contradiction
    rename_i q eq
    obtain ⟨op,hit,_⟩ := Option.bind_eq_some.mp eq
    have ok : (op.symbol == symbol) = true := List.find?_some (p := fun x : Atomic.Op => x.symbol == symbol) hit
    exact .inr ⟨op,(beq_iff_eq.mp ok).symm⟩

theorem waiting (ran : perform s e symbol xs m h = .ok (none,k)) : load ty k = load ty h := by
  rcases recognized ran with ⟨op,rfl⟩|⟨op,rfl⟩
  · obtain ⟨q,out,valid,_,step,wait,rfl⟩ := issued ran
    simp [load,State.update,step.wait wait]
  · obtain ⟨_,_,_,_,_,_,bad,_⟩ := invoked ran
    cases bad

end Vive.C.Sync.Runtime
