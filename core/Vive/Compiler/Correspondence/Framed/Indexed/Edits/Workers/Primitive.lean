-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Template
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Primitive

/-! Primitive reads and exchanges on well-shaped source storage.
    Their behavior is fixed by presence at the evaluated subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference
variable {s : Slots} {it storage : Reference.Value} {k : UInt64}

theorem Storage.borrow (shape : Storage mode storage) (slot : liveAt s src = .ok storage) (pos : readArg s arg = .ok k) :
    runOp policy s m (.borrowCell dst src arg) =
      match cell? storage k.toNat with
      | none => .ok ⟨false,s,m⟩
      | some value => .ok ⟨true,s.set! dst (some (.reference value)),m⟩ := by
  cases shape <;> simp only [runOp,slot,pos,bind,pure,Except.bind,Except.pure,cell?]
  case single item => cases #[item][k.toNat]? <;> rfl
  case slots n xs _ => cases xs[k.toNat]?.join <;> rfl
  all_goals rename_i xs; cases xs[k.toNat]? <;> rfl

theorem Storage.exchange (shape : Storage .dense storage) (slot : liveAt s dst = .ok storage) (pos : readArg s arg = .ok k)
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

theorem Storage.take (shape : Storage .sparse storage) (slot : liveAt s src = .ok storage) (pos : readArg s arg = .ok k) :
    runOp policy s m (.stake src arg dst) =
      match cell? storage k.toNat with
      | none => .ok ⟨false,s,m⟩
      | some v => .ok ⟨true,(s.set! src (some (vacate storage k.toNat))).set! dst (some v),m⟩ := by
  cases shape with
  | @slots n xs count =>
    simp only [runOp,readIndexed,slot,pos,bind,pure,Except.bind,Except.pure,cell?]
    cases xs[k.toNat]?.join <;> rfl

theorem Storage.put (shape : Storage .sparse storage) (hit : cell? storage k.toNat = some old)
    (slot : liveAt s dst = .ok (vacate storage k.toNat)) (pos : readArg s arg = .ok k)
    (item : liveAt s src = .ok it) :
    runOp policy s m (.sput dst arg src) = .ok ⟨true,(s.set! src none).set! dst (some (set storage k.toNat it)),m⟩ := by
  cases shape with
  | @slots n xs count =>
    have bound := (Array.getElem?_eq_some_iff.mp (occupiedCells.full hit)).1
    have restored : n - 1 + 1 = n := by have := count k.toNat (Option.isSome_iff_exists.mpr ⟨_,hit⟩); omega
    have vacant : (xs.setIfInBounds k.toNat none)[k.toNat]? = some none := by simp [bound]
    simp only [runOp,readIndexed,slot,pos,bind,pure,Except.bind,Except.pure,vacate,vacant,item,restored]
    simp [set,Array.setIfInBounds_setIfInBounds]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
