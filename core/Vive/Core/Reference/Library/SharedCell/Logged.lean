-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Bank
import Vive.Core.Reference.Library.Transfer.Log

/-! A transcript in the actual provider interpreter counts the refused
    attempts and identifies the payload that crossed the successful
    public operation. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider Dialogue
variable {op : Operation} {id : UInt64} {oracle : Oracle σ} {c : Binding p q op}

theorem PortLaw.logging (s : PortLaw d symbol args oracle bank) :
    PortLaw d symbol args (recording oracle emitted) (fun x => bank x.1) where
  publish := fun _ _ _ _ call => s.publish _ _ _ _ call.1
  send := fun _ _ _ _ call => s.send _ _ _ _ call.1

theorem Binding.recorded (s : Supply c oracle bank id item) (initial : Available op (bank h) id) :
    Returned p q op (recording oracle emitted) policy id item m (h,xs) stop mem (k,trace) ↔
      ∃ n out, op.attempt oracle id item m h n out k ∧
        trace = xs ++ Transfer.transcript op.symbol (op.raw id item false) n out ∧
        op.change c.element id (op.receive item out) out.ok (bank h) (bank k) ∧
        stop = op.outcome id (op.receive item out) out.ok ∧ mem = op.memory out := by
  have available : Available op ((fun x : σ × List Exchange => bank x.1) (h,xs)) id := initial
  rw [Binding.returns s.logging available]
  have stable : Transfer.Stable oracle op.retry op.symbol (op.raw id item false) := (s.ready (m := m) initial).stable
  simp only [Operation.attempt,Transfer.transcript_iff stable,and_assoc]

end Vive.Core.Reference.Library.SharedCell
