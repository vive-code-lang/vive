-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Bank

/-! Under the provider's ordinary C memory contract, transporting
    a handle or whole descriptor leaves the Reference memory intact.
    Only a successful close retires one reserved element. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider (Oracle)
open Provider.Shared (Bank accepts)
variable {oracle : Oracle σ} {bank : σ → Bank} {op : Operation} {id : UInt64}

def Honored (d : Proc) (symbol : String) (args : Slots) (oracle : Oracle σ) (bank : σ → Bank) :=
  ∀ m h out k, oracle (.external symbol) args m h out k →
    Provider.Contract Dialogue.payload d args m out ∧ accepts d args out (bank h) (bank k)

theorem Honored.staged (s : Honored d symbol args oracle bank) : PortLaw d symbol args oracle bank where
  publish := fun _ _ _ _ ran => Dialogue.published (s _ _ _ _ ran).1 (fun _ p => p rfl)
  send := fun _ _ _ _ ran => (s _ _ _ _ ran).2

def Unborrowed (args : Slots) := ∀ b, some (Value.byteView b) ∉ args

private theorem memory (edits : Provider.Edits d args m n) (pure_ : Unborrowed args) : n = m := by
  cases edits with
  | empty => rfl
  | field _ access _ _ =>
    obtain ⟨_,_,_,_,hit⟩ := access
    rw [CallInventory.value_eq_join] at hit
    obtain ⟨_,at_,eq⟩ := Option.bind_eq_some.mp hit
    cases eq
    exact (pure_ _ (Array.mem_of_getElem? at_)).elim

theorem Honored.memory (s : Honored d symbol args oracle bank) (data : Unborrowed args)
    (reply : oracle (.external symbol) args m h out k) : out.mem = m :=
  SharedCell.memory (s _ _ _ _ reply).1.edits data

theorem Honored.preserves (s : Honored d symbol args oracle bank) (data : Unborrowed args)
    (calls : Provider.Attempt oracle retry (.external symbol) args m h n out k) : out.mem = m := by
  induction calls with
  | stop reply _ => exact s.memory data reply
  | again _ reply _ _ ih => exact ih.trans (s.memory data reply)

theorem Operation.unborrowed (op : Operation) : Unborrowed (op.raw id item false) := by
  intro v
  cases op <;> simp [Operation.raw,full,word]

abbrev Transport (c : Binding p q op) (oracle : Oracle σ) (bank : σ → Bank) (id : UInt64) (item : Value) :=
  Honored c.body.callee.decl op.symbol (op.raw id item false) oracle bank

theorem Binding.memory {c : Binding p q op} (sent : Transport c oracle bank id item) (initial : Available op (bank h) id)
    (run : Returned p q op oracle policy id item m h (.returned ok slots) mem k) :
    mem = if op = .close ∧ ok then dispose m else m := by
  obtain ⟨_,out,calls,_,tag,rfl⟩ := (Binding.returns (c := c) sent.staged initial).mp run
  have same := sent.preserves op.unborrowed calls
  unfold Operation.memory
  rw [same]
  by_cases close : op = .close
  · subst op
    have selected : ok = out.ok := (Machine.Stop.returned.inj tag).1
    rw [selected]
  · simp [close]

end Vive.Core.Reference.Library.SharedCell
