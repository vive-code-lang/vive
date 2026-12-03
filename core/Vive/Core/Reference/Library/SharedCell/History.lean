-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Logged
import Vive.Core.Reference.Library.SharedCell.Access

/-! Recover the raw attempt and transcript of a blocking handoff
    from its typed initial or final payload. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider (Oracle Execution recording)
open Dialogue (emitted)
open Provider.Shared (Bank)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank}

def answer (op : Operation) (id : UInt64) (v : Value) (mem : Memory) : Effect := ⟨true,op.raw id v true,mem⟩

def exchanges (op : Operation) (id : UInt64) (v : Value) (n : Nat) :=
  Transfer.transcript op.symbol (op.raw id v false) n (answer op id v {})

private theorem full_inj (h : full x = full y) : x = y := by
  exact congrArg (fun v => payload (.word 0) (some v)) h

theorem Binding.lockLog {c : Binding p q (.lock true)} (s : Supply c oracle bank id (.word 0))
    (initial : bank h id = .ready c.element (full old))
    (ran : Execution p policy (recording oracle emitted) (Machine.frame q #[some (handle id),none,none])
      [] m (h,xs) stop mem (k,ys)) :
    ∃ n, (Operation.lock true).attempt oracle id old m h n (answer (.lock true) id old mem) k ∧
      ys = xs ++ exchanges (.lock true) id old n := by
  have before : Available (.lock true) (bank h) id := by
    intro _ ty v hit
    exact ⟨old,(Provider.Shared.Cell.ready.inj (hit.symm.trans initial)).2⟩
  obtain ⟨n,⟨ok,slots,last⟩,t,log,_,_,atEnd⟩ := (Binding.recorded (policy := policy) s before).mp ⟨_,ran,rfl⟩
  obtain ⟨reply,change_⟩ := s.transition before t
  have yes : ok = true := t.terminal rfl
  subst ok
  let item := (Operation.lock true).receive (.word 0) ⟨true,slots,last⟩
  have same : item = old := full_inj (Provider.Shared.Cell.ready.inj (change_.1.symm.trans initial)).2
  change slots = (Operation.lock true).raw id item true at reply
  rw [same] at reply
  change mem = last at atEnd
  subst slots
  subst last
  exact ⟨n,t,log⟩

theorem Binding.unlockLog {c : Binding p q .unlock} (s : Supply c oracle bank id value)
    (ran : Execution p policy (recording oracle emitted) (Machine.frame q #[some (guardValue id),some value,none])
      [] m (h,xs) stop mem (k,ys)) :
    ∃ n, Operation.unlock.attempt oracle id value m h n (answer .unlock id value mem) k ∧
      ys = xs ++ exchanges .unlock id value n := by
  have before : Available .unlock (bank h) id := fun no => by cases no
  obtain ⟨n,⟨ok,slots,last⟩,t,log,_,_,atEnd⟩ := (Binding.recorded (policy := policy) s before).mp ⟨_,ran,rfl⟩
  obtain ⟨reply,_⟩ := s.transition before t
  have yes : ok = true := t.terminal rfl
  subst ok
  change slots = Operation.unlock.raw id value true at reply
  change mem = last at atEnd
  subst slots
  subst last
  exact ⟨n,t,log⟩

end Vive.Core.Reference.Library.SharedCell
