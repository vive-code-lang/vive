-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.History

/-! Reconstruct the complete public call from a successful raw
    acquisition or release after any finite sequence of retries. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider (Oracle Execution recording)
open Dialogue (emitted reveal)
open Provider.Shared (Bank install)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank}

theorem Binding.acquire {c : Binding p q (.lock true)} (s : Supply c oracle bank id (.word 0))
    (start : Resident (bank h) id)
    (t : (Operation.lock true).attempt oracle id old m h n (answer (.lock true) id old mem) k) :
    ∃ slots, Execution p policy (recording oracle emitted) (Machine.frame q #[some (handle id),none,none])
      [] m (h,xs) (.returned true slots) mem (k,xs ++ exchanges (.lock true) id old n) ∧
      Prefix (acquired id old) slots ∧ bank h id = .ready c.element (full old) ∧
      bank k = install (bank h) id (.held c.element) := by
  have available : Available (.lock true) (bank h) id := fun _ => start
  obtain ⟨_,changed⟩ := s.transition available t
  have run : Returned p q (.lock true) (recording oracle emitted) policy id (.word 0) m (h,xs)
      (.returned true (acquired id old)) mem (k,xs ++ exchanges (.lock true) id old n) :=
    (Binding.recorded s available).mpr ⟨n,_,t,rfl,changed,rfl,rfl⟩
  obtain ⟨stop,execution,obs⟩ := run
  rw [← c.body.arity true] at obs
  obtain ⟨slots,rfl,shape⟩ := reveal (want := acquired id old) obs
  exact ⟨slots,execution,shape,changed⟩

theorem Binding.release {c : Binding p q .unlock} (s : Supply c oracle bank id value)
    (t : Operation.unlock.attempt oracle id value m h n (answer .unlock id value mem) k) :
    ∃ slots, Execution p policy (recording oracle emitted) (Machine.frame q #[some (guardValue id),some value,none])
      [] m (h,xs) (.returned true slots) mem (k,xs ++ exchanges .unlock id value n) ∧
      Prefix (restored id) slots ∧ bank h id = .held c.element ∧
      bank k = install (bank h) id (.ready c.element (full value)) := by
  have available : Available .unlock (bank h) id := fun no => by cases no
  obtain ⟨_,changed⟩ := s.transition available t
  have run : Returned p q .unlock (recording oracle emitted) policy id value m (h,xs)
      (.returned true (restored id)) mem (k,xs ++ exchanges .unlock id value n) :=
    (Binding.recorded s available).mpr ⟨n,_,t,rfl,changed,rfl,rfl⟩
  obtain ⟨stop,execution,obs⟩ := run
  rw [← c.body.arity true] at obs
  obtain ⟨slots,rfl,shape⟩ := reveal (want := restored id) obs
  exact ⟨slots,execution,shape,changed⟩

end Vive.Core.Reference.Library.SharedCell
