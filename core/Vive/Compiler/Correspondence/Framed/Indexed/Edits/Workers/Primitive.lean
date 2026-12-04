-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Template
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Primitive

/-! Primitive reads and exchanges on well-shaped source storage.
    Their behavior is fixed by presence at the evaluated subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference
variable {s : Slots} {it storage : Reference.Value} {k : UInt64}

theorem Storage.borrow (shape : Storage storage) (slot : liveAt s src = .ok storage) (pos : readArg s arg = .ok k) :
    runOp policy s m (.borrowCell dst src arg) =
      match cell? storage k.toNat with
      | none => .ok ⟨false,s,m⟩
      | some value => .ok ⟨true,s.set! dst (some (.reference value)),m⟩ := by
  cases shape <;> rename_i xs <;> simp only [runOp,slot,pos,bind,pure,Except.bind,Except.pure,cell?]
  all_goals cases xs[k.toNat]? <;> rfl

theorem Storage.exchange (shape : Storage storage) (slot : liveAt s dst = .ok storage) (pos : readArg s arg = .ok k)
    (item : liveAt s src = .ok it) :
    runOp policy s m (.exchange dst arg src) =
      match cell? storage k.toNat with
      | none => .ok ⟨false,s,m⟩
      | some value => .ok ⟨true,swapped s dst src (set storage k.toNat it) value,m⟩ := by
  cases shape with
  | @array xs =>
    simp only [runOp,slot,pos,item,bind,pure,Except.bind,Except.pure,cell?]
    cases xs[k.toNat]? <;> rfl
  | @buffer cap xs =>
    rw [exchange_buffer_at slot pos item]
    by_cases h : k.toNat < xs.size
    · simp [IndexedBuffer.exchange,cell?,set,swapped,Array.setIfInBounds,h]
    · simp [IndexedBuffer.exchange,cell?,h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
