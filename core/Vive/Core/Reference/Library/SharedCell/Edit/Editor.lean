-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Cycle
import Vive.Core.Reference.Provider.Calls.Check
import Vive.Core.Reference.FrameOccupancy.Composition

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

structure Verified (source : Program) (b : Linked p q) where
  isolated : Provider.Calls.Selection p b.editor.name .isolated
  local_ : Provider.Calls.unlinked p isolated.restrictions
  clear : Provider.Calls.discharges p isolated.restrictions
  live : retained b.editor.proc.decl
  frames : FrameOccupancy.Composition.Certificate source p b.editor.name

def verify? (source : Program) (b : Linked p q) : Option (Verified source b) := do
  let s ← Provider.Calls.select? p b.editor.name .isolated
  if h : Provider.Calls.unlinked p s.restrictions ∧ Provider.Calls.discharges p s.restrictions ∧
      retained b.editor.proc.decl then
    let frames ← (FrameOccupancy.Composition.certify source p b.editor.name).toOption
    return ⟨s,h.1,h.2.1,h.2.2,frames⟩
  none

private theorem found (b : Linked p q) : p.findProc? b.editor.name = some b.editor.proc := by
  rw [Checked.findProc?_eq]
  exact Provider.resolved b.editor.found

theorem Verified.plain (v : Verified source b) : b.editor.proc.decl.nativeLeaf = none := by
  apply Provider.Calls.isolated (Provider.Calls.no_imports v.local_) v.isolated.closed (Provider.Calls.member_of (found b))
  rw [Provider.Calls.name_of (found b)]
  exact v.isolated.allowed

theorem Verified.editor_iff (v : Verified source b) :
    Invocation p policy oracle b.editor.proc xs m h stop mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame b.editor.proc xs) [] m = .ok (stop,mem) := by
  simp only [Invocation,v.plain]
  exact v.isolated.isolated (found b) v.local_

private theorem slot {i : Nat} (r : FrameOccupancy.Composition.Returned d args ok slots) (h : d.args[i]?.any (d.liveOnExit ok)) :
    ∃ value, slots[i]! = some value := by
  cases arg : d.args[i]? with
  | none => simp [arg] at h
  | some s =>
    have live := r.present i s arg
    simp only [arg,Option.any_some] at h
    rw [h,← CallInventory.value_eq_join] at live
    exact Option.isSome_iff_exists.mp live

theorem Verified.edits (v : Verified source b) (inputs : Inputs p.records b.editor.proc.decl args)
    (run : Invocation p policy oracle b.editor.proc args m h stop mem k) :
    ∃ ok slots ctx' item', stop = .returned ok slots ∧ slots[0]! = some ctx' ∧ slots[1]! = some item' := by
  obtain ⟨_,fuel,raw⟩ := v.editor_iff.mp run
  simp only [Invocation,v.plain] at run
  obtain ⟨ok,slots,rfl⟩ := v.isolated.ordinary (found b) v.clear run
  have outputs := FrameOccupancy.Composition.returned v.frames (found b) inputs raw
  obtain ⟨ctx,left⟩ := slot outputs (v.live ok).1
  obtain ⟨val,right⟩ := slot outputs (v.live ok).2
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
