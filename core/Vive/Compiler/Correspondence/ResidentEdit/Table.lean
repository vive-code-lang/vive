-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Frame
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Primitive

/-! Fixed arrays supply a copy of the selected element. A sparse
    table moves the element out, then fills precisely that vacancy. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
open Framed.Indexed.Edits (cell? set)
open Framed.Indexed.Edits.Workers (Storage vacate)
variable {b : Case}

private theorem array (u : Given b) (h : b.kind = .array n) :
    Storage .dense u.x.owner.value ∧ cell? u.x.owner.value u.x.index.toNat = u.x.read ∧
      set u.x.owner.value u.x.index.toNat u.y.item = u.y.owner u.x := by
  have eq := u.kind.trans h
  unfold Input.read Answer.owner
  cases x : u.x.owner <;> simp [x,Container.kind] at eq
  exact ⟨.array,rfl,rfl⟩

theorem get (u : Given b) (k : b.kind = .array n) (slot : liveAt s src = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) :
    runOp p s m (.borrowCell dst src arg) =
      .ok ⟨b.present, if b.present then s.set! dst (some (.reference u.x.old)) else s,m⟩ := by
  obtain ⟨shape,read,_⟩ := u.array k
  rw [shape.borrow slot i,read,u.old]
  split <;> rename_i h <;> simp_all

theorem swap (u : Given b) (k : b.kind = .array n) (active : b.present = true) (slot : liveAt s dst = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) (item : liveAt s src = .ok u.y.item) :
    runOp p s m (.exchange dst arg src) =
      .ok ⟨true,(s.set! dst (some (u.y.owner u.x))).set! src (some u.x.old),m⟩ := by
  obtain ⟨shape,read,write⟩ := u.array k
  rw [shape.exchange slot i item,read,u.active active,write]
  rfl

private theorem sparse (u : Given b) (k : b.kind = .sparse) :
    Storage .sparse u.x.owner.value ∧ cell? u.x.owner.value u.x.index.toNat = u.x.read ∧
      vacate u.x.owner.value u.x.index.toNat = u.x.vacant ∧
      set u.x.owner.value u.x.index.toNat u.y.item = u.y.owner u.x := by
  have eq := u.kind.trans k
  have count := u.valid
  unfold Input.read Input.vacant Answer.owner
  cases h : u.x.owner <;> simp [h,Container.kind] at eq
  rw [h] at count
  exact ⟨.slots count,rfl,rfl,rfl⟩

theorem remove (u : Given b) (k : b.kind = .sparse) (slot : liveAt s src = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) :
    runOp p s m (.stake src arg dst) =
      .ok ⟨b.present, if b.present then (s.set! src (some u.x.vacant)).set! dst (some u.x.old) else s,m⟩ := by
  obtain ⟨shape,read,hole,_⟩ := u.sparse k
  rw [shape.take slot i,read,u.old,hole]
  split <;> rename_i h <;> simp_all

theorem insert (u : Given b) (k : b.kind = .sparse) (active : b.present = true)
    (slot : liveAt s src = .ok u.x.vacant) (i : readArg s arg = .ok u.x.index) (item : liveAt s dst = .ok u.y.item) :
    runOp p s m (.sput src arg dst) = .ok ⟨true,(s.set! dst none).set! src (some (u.y.owner u.x)),m⟩ := by
  obtain ⟨shape,read,hole,write⟩ := u.sparse k
  rw [←hole] at slot
  rw [shape.put (read.trans (u.active active)) slot i item,write]

end Vive.Compiler.Correspondence.ResidentEdit.Given
