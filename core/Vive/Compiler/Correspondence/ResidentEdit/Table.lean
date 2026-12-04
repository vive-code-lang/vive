-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Frame
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Primitive

/-! Fixed arrays supply a copy of the selected element. A sparse
    table moves the element out, then fills precisely that vacancy. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
open Framed.Indexed.Edits (cell? set)
open Framed.Indexed.Edits.Workers (Storage)
variable {b : Case}

private theorem array (u : Given b) (h : b.kind = .array) :
    Storage u.x.owner.value ∧ cell? u.x.owner.value u.x.index.toNat = u.x.read ∧
      set u.x.owner.value u.x.index.toNat u.y.item = u.y.owner u.x := by
  have eq := u.kind.trans h
  unfold Input.read Answer.owner
  cases x : u.x.owner <;> simp [x,Container.kind] at eq
  exact ⟨.array,rfl,rfl⟩

theorem get (u : Given b) (k : b.kind = .array) (slot : liveAt s src = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) :
    runOp p s m (.borrowCell dst src arg) =
      .ok ⟨b.present, if b.present then s.set! dst (some (.reference u.x.old)) else s,m⟩ := by
  obtain ⟨shape,read,_⟩ := u.array k
  rw [shape.borrow slot i,read,u.old]
  split <;> rename_i h <;> simp_all

theorem swap (u : Given b) (k : b.kind = .array) (active : b.present = true) (slot : liveAt s dst = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) (item : liveAt s src = .ok u.y.item) :
    runOp p s m (.exchange dst arg src) =
      .ok ⟨true,(s.set! dst (some (u.y.owner u.x))).set! src (some u.x.old),m⟩ := by
  obtain ⟨shape,read,write⟩ := u.array k
  rw [shape.exchange slot i item,read,u.active active,write]
  rfl

private theorem sparse (u : Given b) (k : b.kind = .sparse) : ∃ n vs, u.x.owner = .sparse n vs := by
  have eq := u.kind.trans k
  cases h : u.x.owner <;> simp [h,Container.kind] at eq
  exact ⟨_,_,rfl⟩

theorem remove (u : Given b) (k : b.kind = .sparse) (slot : liveAt s src = .ok u.x.owner.value)
    (i : readArg s arg = .ok u.x.index) :
    runOp p s m (.stake src arg dst) =
      .ok ⟨b.present, if b.present then (s.set! src (some u.x.vacant)).set! dst (some u.x.old) else s,m⟩ := by
  obtain ⟨n,vs,src_⟩ := u.sparse k
  have read : readIndexed s src = .ok (n,vs) := by simp [readIndexed,slot,src_,Container.value,bind,Except.bind,pure,Except.pure]
  have cell : vs[u.x.index.toNat]?.join = u.x.read := by simp [Input.read,src_,Container.load]
  simp only [runOp,read,i,bind,Except.bind,pure,Except.pure,cell,u.old]
  by_cases ok : b.present = true <;> simp [ok,Input.vacant,src_]

theorem insert (u : Given b) (k : b.kind = .sparse) (active : b.present = true)
    (slot : liveAt s src = .ok u.x.vacant) (i : readArg s arg = .ok u.x.index) (item : liveAt s dst = .ok u.y.item) :
    runOp p s m (.sput src arg dst) = .ok ⟨true,(s.set! dst none).set! src (some (u.y.owner u.x)),m⟩ := by
  obtain ⟨n,vs,src_⟩ := u.sparse k
  let pos := u.x.index.toNat
  have read : readIndexed s src = .ok (n-1,vs.setIfInBounds pos none) := by
    simp [readIndexed,slot,Input.vacant,src_,pos,bind,Except.bind,pure,Except.pure]
  have present : vs[pos]?.join.isSome = true := by simpa [Input.read,Container.load,src_,pos] using u.hit.trans active
  have well := u.valid
  rw [src_] at well
  have count : n-1+1=n := by have := well pos present; omega
  have inside : pos < vs.size := by
    by_cases no : pos < vs.size
    · exact no
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt no)] at present
    cases present
  have empty : (vs.setIfInBounds pos none)[pos]? = some none := by simp [inside]
  simp only [runOp,read,i,bind,Except.bind,pure,Except.pure]
  simp only [←show pos = u.x.index.toNat from rfl,empty,item,count]
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds,Answer.owner,Container.put,src_,pos,bind,Except.bind]

end Vive.Compiler.Correspondence.ResidentEdit.Given
