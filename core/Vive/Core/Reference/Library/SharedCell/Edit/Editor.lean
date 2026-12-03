-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Cycle
import Vive.Core.Reference.Library.Dialogue.Worker

/-! Discharge the editing callback's obligations from its actual
    isolation, fault and frame certificates. Only the received
    payload and the caller's context need the editor's input layout. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open FrameOccupancy.Composition (Inputs)
open Provider.Shared (Bank)
open Provider (Oracle Invocation)
variable {oracle : Oracle σ} {bank : σ → Bank} {b : Linked p q} {id : UInt64}

def retained (d : Proc) :=
  ∀ ok, (d.args[0]?).any (d.liveOnExit ok) ∧ (d.args[1]?).any (d.liveOnExit ok)

instance : Decidable (retained d) := by unfold retained; infer_instance

structure Verified (source : Program) (b : Linked p q) extends Dialogue.Worker source b.editor where
  live : retained b.editor.proc.decl

def verify? (source : Program) (b : Linked p q) : Option (Verified source b) := do
  let worker ← Dialogue.worker? source b.editor
  if h : retained b.editor.proc.decl then some ⟨worker,h⟩ else none

theorem Verified.plain (v : Verified source b) : b.editor.proc.decl.nativeLeaf = none := v.toWorker.plain

theorem Verified.editor_iff (v : Verified source b) :
    Invocation p policy oracle b.editor.proc xs m h stop mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame b.editor.proc xs) [] m = .ok (stop,mem) :=
  v.toWorker.pure_iff

theorem Verified.edits (v : Verified source b) (inputs : Inputs p.records b.editor.proc.decl args)
    (run : Invocation p policy oracle b.editor.proc args m h stop mem k) :
    ∃ ok slots ctx' item', stop = .returned ok slots ∧ slots[0]! = some ctx' ∧ slots[1]! = some item' := by
  obtain ⟨ok,slots,rfl,outputs⟩ := v.toWorker.returns inputs run
  obtain ⟨ctx,left⟩ := Dialogue.slot outputs (v.live ok).1
  obtain ⟨val,right⟩ := Dialogue.slot outputs (v.live ok).2
  exact ⟨ok,slots,ctx,val,rfl,left,right⟩

def Input (b : Linked p q) (bank : Bank) (id : UInt64) (ctx : Value) :=
  ∀ item, bank id = .ready b.lock.binding.element (full item) →
    Inputs p.records b.editor.proc.decl #[some ctx,some item]

theorem Verified.laws (v : Verified source b)
    (lock : Supply b.lock.binding oracle bank id (.word 0))
    (unlock : ∀ value, Supply b.unlock.binding oracle bank id value)
    (initial_ : Input b (bank h) id ctx) : Laws b oracle bank id policy ctx h where
  lock := lock
  unlock := unlock
  edit := fun _ _ _ _ _ _ before _ ran => v.edits (initial_ _ before) ran

end Vive.Core.Reference.Library.SharedCell.Edit
