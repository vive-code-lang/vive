-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scope
import Vive.Core.Reference.Library.SharedCell.Memory

/-! Provider contracts at the raw shared-cell and atomic ABI.
    The shared bank, share counts and token registry have
    distinct identities even when the numeric keys coincide. -/
namespace Vive.Core.Reference.Library.TaskGroup

open Provider (Oracle)
open Dialogue (Reported)
open Cancellation (Emitted)

def counted (op : SharedCell.Operation) (key : UInt64) (counts : Counts) :=
  match op with
  | .retain => writeCount counts key (counts key+1)
  | .release => writeCount counts key (counts key-1)
  | _ => counts

/-- Refcounts can change only at a share acquire or release. The
    transport law supplies the bank transition and ordinary C writes. -/
structure Ports (p : Checked) (oracle : Oracle σ) (load : σ → Store) (key : UInt64) (ty : Ty) : Prop where
  cell : ∀ {q op} (c : SharedCell.Binding p q op), op.route c.element = op.route ty → ∀ item,
    SharedCell.Transport c oracle (fun h => (load h).bank) key item
  count : ∀ (op : SharedCell.Operation) key item m h out k, oracle (.external op.symbol) (op.raw key item false) m h out k →
    (load k).shares = counted op key (load h).shares ∧ (load k).tokens = (load h).tokens
  abi : Provider.Supplies p oracle Dialogue.Published
  atomic : Cancellation.Faithful oracle (fun h => (load h).tokens)
  separate : ∀ m h x n k event, Reported oracle m h x n k → Emitted x event →
    (load k).bank = (load h).bank ∧ (load k).shares = (load h).shares ∧ n = m

variable {oracle : Oracle σ} {load : σ → Store} {op : SharedCell.Operation}

theorem Ports.counts (provided : Ports p oracle load key ty) (attempt : op.attempt oracle key item m h n out k) :
    (load k).shares = counted op key (load h).shares ∧ (load k).tokens = (load h).tokens := by
  induction attempt with
  | stop raw _ => exact provided.count op _ _ _ _ _ _ raw
  | again retry raw _ _ ih =>
    obtain ⟨shares,tokens⟩ := provided.count op _ _ _ _ _ _ raw
    rw [shares,tokens] at ih
    cases op <;> first | exact ih | cases retry

theorem Ports.shared {c : SharedCell.Binding p q op} (given : Ports p oracle load key ty)
    (kind : op.route c.element = op.route ty)
    (start : SharedCell.Available op (load h).bank key)
    (run : SharedCell.Returned p q op oracle policy key item m h stop mem k) :
    ∃ val ok, op.change c.element key val ok (load h).bank (load k).bank ∧
      stop = op.outcome key val ok ∧ (op.retry → ok) ∧
      (load k).shares = counted op key (load h).shares ∧ (load k).tokens = (load h).tokens ∧
      mem = (if op = .close ∧ ok then SharedCell.dispose m else m) ∧
      (op.receives.isNone → val = item) := by
  have law := given.cell c kind item
  obtain ⟨_,out,calls,bank,tag,rfl⟩ := (SharedCell.Binding.returns law.staged start).mp run
  obtain ⟨counts,tokens⟩ := given.counts calls
  refine ⟨_,out.ok,bank,tag,calls.terminal,counts,tokens,?_,?_⟩
  · rw [SharedCell.Operation.memory,law.preserves op.unborrowed calls]
  · cases op <;> simp [SharedCell.Operation.receive,SharedCell.Operation.receives]

end Vive.Core.Reference.Library.TaskGroup
